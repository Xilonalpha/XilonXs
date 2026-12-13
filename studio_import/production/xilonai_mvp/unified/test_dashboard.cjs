const { chromium }=require(process.env.PLAYWRIGHT_MODULE||"playwright");
const assert=require("node:assert/strict");
async function main(){
 const b=await chromium.launch({executablePath:process.env.XILON_BROWSER||undefined,args:["--no-sandbox","--disable-dev-shm-usage"]});
 try{
  const p=await b.newPage({viewport:{width:390,height:900}});
  const errors=[];p.on("pageerror",e=>errors.push(String(e)));
  await p.goto(process.env.XILON_DASHBOARD||"http://127.0.0.1:8782");
  const mode=p.locator("#mode"),box=p.locator("#input"), run=p.locator("#run"), status=p.locator("#status");
  await mode.selectOption("shifts-start");
  await p.waitForFunction(()=>document.querySelector("#input").value.includes("xilon-shifts"));
  await run.click();await p.waitForFunction(()=>document.querySelector("#status").textContent==="UNRESOLVED");
  assert.equal(await p.locator("#resume-result").isVisible(),true);
  await p.locator("#resume-result").click();
  assert.equal(await mode.inputValue(),"shifts-resume");
  assert.equal(JSON.parse(await box.inputValue()).frontier.format,"xilon-resume-1");
  await run.click();
  await p.waitForFunction(()=>document.querySelector("#status").textContent==="CERTIFIED");
  const z=JSON.parse(await p.locator("#result").textContent());
  assert.equal(z.evidence.resumed,13);
  assert.deepEqual(z.evidence.result.weights,[2,3,4,5,6]);
  const d=p.waitForEvent("download");
  await p.locator("#save").click();assert.equal((await d).suggestedFilename(),"xilon-receipt.json");
  assert.deepEqual(errors,[]);
  assert.equal(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
  console.log("Chromium 390px: saved 13 branches, resumed via dashboard, verified exact set, downloaded report.");
 }finally{await b.close();}
}
main().catch(e=>{console.error(e);process.exit(1);});
