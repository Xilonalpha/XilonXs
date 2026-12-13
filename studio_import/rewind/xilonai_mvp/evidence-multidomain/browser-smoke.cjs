const assert=require('node:assert/strict');
const {chromium}=require('/opt/codex/cua_node/lib/node_modules/playwright');
const pack=require('@sparticuz/chromium');
(async()=>{
 const browser=await chromium.launch({executablePath:await pack.executablePath(),args:pack.args});
 try{
  const page=await browser.newPage({viewport:{width:390,height:844},acceptDownloads:true});
  const errors=[];page.on('pageerror',e=>errors.push(String(e)));
  await page.goto('http://127.0.0.1:8897/');
  await page.waitForFunction(()=>document.querySelector('#input').value.includes('required'));
  const check=async(mode,key,status,listLen)=>{
    await page.locator('[data-domain="'+mode+'"]').click();
    await page.waitForFunction(k=>document.querySelector('#input').value.includes(k),key);
    await page.locator('#run').click();
    await page.waitForFunction(s=>document.querySelector('#status').textContent.includes(s),status);
    assert.equal(await page.locator('#domain-summary li').count(),listLen);
  };
  await check('domain-cover','required','cost minim 12',3);
  await check('domain-assign','resources','cost minim: 265',4);
  await check('domain-budget','budget','cost minim 930',3);
  const event=page.waitForEvent('download');await page.locator('#save').click();
  const out=await event;await out.saveAs('/tmp/xilon-multi-browser/receipt.json');
  await page.locator('#replay-diff').click();
  assert.equal(await page.locator('#mode').inputValue(),'domain-replay');
  await page.locator('#run').click();
  await page.waitForFunction(()=>document.querySelector('#status').textContent.startsWith('Certificat verificat'));
  await page.locator('#input').fill('');
  await page.locator('#import-data').setInputFiles('/tmp/xilon-multi-browser/receipt.json');
  await page.waitForFunction(()=>document.querySelector('#input').value.includes('scope_sha256'));
  await page.locator('#run').click();
  await page.waitForFunction(()=>document.querySelector('#status').textContent.startsWith('Certificat verificat'));
  assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  assert.deepEqual(errors,[]);
  console.log('PASS 390px: 3 domenii, rezultate vizibile, export, replay direct și reimport al raportului; fără overflow.');
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
