const {chromium}=require(process.env.PLAYWRIGHT_MODULE||"playwright");
const a=require("node:assert/strict");
async function run(){
 const b=await chromium.launch({executablePath:process.env.XILON_BROWSER||undefined,args:["--no-sandbox","--disable-dev-shm-usage"]});
 try{
  const p=await b.newPage({viewport:{width:390,height:900}});const errors=[];
  p.on("pageerror",e=>errors.push(String(e)));
  await p.goto("http://127.0.0.1:8782");
  await p.locator("#mode").selectOption("rule-diff");
  await p.waitForFunction(()=>document.querySelector("#before").value.includes("production_duration"));
  a.equal(await p.locator("#before").isVisible(),true); a.equal(await p.locator("#input").isVisible(),false);
  await p.locator("#run").click();await p.waitForFunction(()=>document.querySelector("#status").textContent.includes("Unele planuri"));
  a.match(await p.locator("#rule-summary").textContent(),/delivery=13/);
  const event=p.waitForEvent("download");await p.locator("#save").click();a.equal((await event).suggestedFilename(),"xilon-receipt.json");
  await p.locator("#replay-diff").click();
  a.equal(await p.locator("#mode").inputValue(),"rule-diff-replay");a.equal(await p.locator("#input").isVisible(),true);
  await p.locator("#run").click();await p.waitForFunction(()=>document.querySelector("#status").textContent.includes("Unele planuri"));
  a.deepEqual(errors,[]);a.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
  console.log("Chromium 390px: dual CSV form, mixed verdict with witnesses, JSON download, independent replay control.");
 }finally{await b.close();}
}
run().catch(e=>{console.error(e);process.exit(1);});
