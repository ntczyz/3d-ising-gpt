"""Index recoverable statements about proof gaps, retaining original locations."""
from pathlib import Path
import re
pat=re.compile(r'纸面|书面|尚未|未形式化|未.*(?:Lean|形式化)|(?:Lean|形式化).*未|条件性|外部假设|外部输入|前提|缺少|仍缺|conditional|not (?:fully )?(?:formaliz|mechaniz)|not.*formalization|remains.*(?:open|unproved)',re.I)
out=['# 历史形式化缺口原文索引','', '按文件及行号回到原论证。关键词命中也可能是已解决事项的历史状态或数学开放问题；本索引不是失败运行日志。排除本轮生成的审计与报告，避免自我引用。','']
for p in sorted(Path('.').glob('*.md')):
    if '39' in p.stem: continue
    hits=[]
    for i,line in enumerate(p.read_text(encoding='utf-8-sig').splitlines(),1):
        for s in re.split(r'(?<=[。！？])|(?<=\. )',line):
            if pat.search(s):
                hits.append(f'- L{i}　{s.strip()}')
    if hits: out.extend(['## '+p.name,'',*hits,''])
Path('ProofGapIndex39.md').write_text('\n'.join(out),encoding='utf-8')
