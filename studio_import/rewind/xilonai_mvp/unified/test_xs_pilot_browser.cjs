const {chromium}=require(process.env.PLAYWRIGHT_MODULE||"playwright");
const assert=require("node:assert/strict");
(async()=>{
 const b=await chromium.launch({executablePath:process.env.XILON_BROWSER||undefined,args:["--no-sandbox","--disable-dev-shm-usage"]});
 try {
  const page=await b.newPage({viewport:{width:390,height:900}});
  const errors=[];page.on("pageerror",e=>errors.push(String(e)));
  await page.goto(process.env.XILON_DASHBOARD||"http://127.0.0.1:8779");
  await page.getByRole("button",{name:"Rewind · pilot pe XilonXs"}).click();
  assert.equal(await page.locator("#mode").inputValue(),"rewind-pilot-xs");
  await page.locator("#run").click();
  await page.waitForFunction(()=>document.querySelector("#status").textContent.includes("28 de execuții verificate"));
  const v=JSON.parse(await page.locator("#result").textContent());
  assert.equal(v.status,"VERIFIED_PILOT");
  assert.equal(v.evidence.thresholds["128"].before,8129);
  assert.match(await page.locator("#rule-summary").textContent(),/8129 → 1/);
  const event=page.waitForEvent("download");
  await page.locator("#save").click();
  assert.equal((await event).suggestedFilename(),"xilon-receipt.json");
  await page.locator("#replay-diff").click();
  assert.equal(await page.locator("#mode").inputValue(),"rewind-replay");
  await page.locator("#run").click();
  await page.waitForFunction(()=>document.querySelector("#status").textContent.includes("minimum 1 teste"));
  const r=JSON.parse(await page.locator("#result").textContent());
  assert.equal(r.status,"CERTIFIED_MINIMUM");
  assert.equal(r.evidence.minimum_tests,1);
  assert.deepEqual(errors,[]);
  assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),true);
  console.log("Chromium 390 px: pilot on both commits, report export, mathematical replay, no overflow.");
 } finally {await b.close();}
})().catch(err=>{console.error(err);process.exit(1);});
