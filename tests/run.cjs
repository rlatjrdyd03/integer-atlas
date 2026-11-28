// Run the browser checks in Node using the same worker engine and message API.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const { setImmediate } = require('node:timers');
const source = fs.readFileSync(path.join(__dirname, '../worker.js'), 'utf8');
const html = fs.readFileSync(path.join(__dirname, 'properties.html'), 'utf8');
const context = {
  performance, setTimeout, clearTimeout,
  window: {}, document: { getElementById: () => ({ textContent: '' }) },
  Worker: class {
    constructor() {
      this.scope = { postMessage: data => this.onmessage?.({ data }) };
      vm.runInNewContext(source + '\n__compendiumWorkerMain(scope);', {
        performance, setTimeout: (fn, ms) => ms === 0 ? setImmediate(fn) : setTimeout(fn, ms), clearTimeout, scope: this.scope
      });
    }
    postMessage(data) { this.scope.onmessage({ data }); }
    terminate() {}
  }
};
vm.runInNewContext(html.match(/<script>([\s\S]*?)<\/script>/)[1], context);
context.window.checksDone.then(result => {
  console.log(JSON.stringify(result, null, 2));
  if (!result.passed) process.exitCode = 1;
});
