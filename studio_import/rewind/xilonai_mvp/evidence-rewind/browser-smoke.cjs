const assert=require('node:assert/strict');
const pw=require(process.env.PLAYWRIGHT_MODULE||'playwright');
const pack=require(process.env.CHROMIUM_MODULE||'@sparticuz/chromium');
(async()=>{
 const browser=await pw.chromium.launch({executablePath:await pack.executablePath(),args:pack.args});
 try{
  const page=await browser.newPage({viewport:{width:390,height:844},acceptDownloads:true});
  const errors=[];page.on('pageerror',e=>errors.push(String(e)));
  await page.goto(process.env.STUDIO_URL||'http://127.0.0.1:8897/');
  assert.equal(await page.locator('#mode').inputValue(),'rewind');
  await page.waitForFunction(()=>document.querySelector('#after').value.includes('a_fast'));
  await page.locator('#run').click();
  await page.waitForFunction(()=>document.querySelector('#status').textContent.includes('minimum 2 teste'));
  assert.equal(await page.locator('#domain-summary li').count(),2);
  assert.match(await page.locator('#domain-summary').innerText(),/a_fast, b_fast, c_fast/);
  const event=page.waitForEvent('download');await page.locator('#save').click();
  const out=await event;const path=await out.path();assert.ok(path);
  await page.locator('#replay-diff').click();
  assert.equal(await page.locator('#mode').inputValue(),'rewind-replay');
  await page.locator('#run').click();
  await page.waitForFunction(()=>document.querySelector('#status').textContent.includes('minimum 2 teste'));
  await page.locator('#input').fill('');
  await page.locator('#import-data').setInputFiles({name:'rewind.json',mimeType:'application/json',buffer:require('node:fs').readFileSync(path)});
  await page.waitForFunction(()=>document.querySelector('#input').value.includes('xilon-rewind/1'));
  await page.locator('#run').click();
  await page.waitForFunction(()=>document.querySelector('#status').textContent.includes('minimum 2 teste'));
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  assert.deepEqual(errors,[]);
  console.log('PASS 390px: 4 effects → 2 cases, direct replay, export, reimport; no overflow.');
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
