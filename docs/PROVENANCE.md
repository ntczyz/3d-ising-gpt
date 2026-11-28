# 执行记录与统计口径

> 本文件说明“这些数字是怎么来的”，以及本机 GPT 会话的可核对元数据。  
> 原始会话转录（约 73 MB JSONL）保存在本机，未上传；这里只保留汇总统计和不可逆的会话标识。

---

## 1. 会话元数据

| 字段 | 值 |
|---|---|
| 会话 ID | `01a217e2-732b-7f52-8ce6-20d279b8cf71` |
| 来源 | Codex Desktop（originator: `Codex Desktop`；source: `vscode`） |
| CLI 版本 | `0.171.0-alpha.13.2` |
| 模型 provider | `openai` |
| 模型标识 | `gpt-6.2-astra`（156 条 `turn_context` 记录均为该值） |
| 会话开始 | 2026-11-26T12:44:06.807Z |
| 会话结束 | 2026-11-27T20:05:10.380Z |
| 香港时间 | 2026-11-26 20:44:06 → 2026-11-28 04:05:10 |
| 时长 | 31 小时 21 分 04 秒 |

> “GPT-6.2 Astra”是会话元数据里的模型标识；本仓库不讨论该标识对应的内部版本细节。  
> 用户在会话中说过“我把你的思维能力加强了”，但 `turn_context` 记录始终是 `gpt-6.2-astra`；本总结不推测具体推理强度设置。

---

## 2. 交互统计

| 指标 | 数值 | 口径 |
|---|---|---|
| 人类指令 | 87 | 去掉 `<environment_context>` 与 `<codex_internal_context>` 后的用户消息 |
| 任务回合 | 138 | `event_msg.task_started` 计数 |
| 助手消息 | 429 | `response_item` 中 `role=assistant` 的消息 |
| 上下文压缩 | 19 | `compacted` / `context_compacted` 事件计数 |
| 研究轮次 | 132 | 项目编号；部分轮次共享 `ResumeN.md` |
| 文件总数 | 1,473 | 不含 `checkpoints/`、`__pycache__/`；原始项目档案 |
| 总体积 | 10.55 MB | 同上 |
| checkpoint ZIP | 364 | `checkpoints/*.zip`；约 793.8 MB |
| Lean 文件 | 746 | `*.lean`（顶层） |
| Lean 行数 | 61,899 | 逐文件行数求和 |
| `theorem`/`example` 声明 | 4,437 | 正则匹配 `theorem` 或 `example` 的行首声明，含 `example` |
| Python 文件 | 325 | `*.py` |
| Python 行数 | 19,051 | 逐文件行数求和 |
| Markdown 文件 | 312 | `*.md`（原始档案；不含本仓库新增 docs） |
| Markdown 行数 | 10,340 | 同上 |

> 说明：`theorem`/`example` 计数是**声明数**，不是“4,437 个独立物理定理”。很多是辅助引理、有限枚举、代数恒等式；请按 `Verify` 日志和文件范围理解。

---

## 3. Token 用量

| 项目 | 数值 |
|---|---|
| 总 token | 623,314,634 |
| 输入 token | 621,263,095 |
| 缓存输入 token | 618,082,816 |
| 输出 token | 2,051,539 |
| 推理输出 token | 660,256 |

口径：会话最后一条 `event_msg.token_count` 的 `total_token_usage`。  
“总 token”包含缓存输入；它不是“实际计费 token”，也不代表 6.23 亿个独立 token 的“思考量”。

---

## 4. 文件统计口径

| 统计 | 方法 |
|---|---|
| 文件数/体积 | `Get-ChildItem -Recurse -File`，排除 `checkpoints/`、`__pycache__/`、`.lake/` |
| Lean 行数 | Python `sum(1 for _ in open(f, encoding='utf-8', errors='ignore'))` |
| 声明数 | 正则匹配 `theorem` 或 `example` 的行首，多行模式 |
| Markdown/Python 行数 | 同上 |
| checkpoint 体积 | `checkpoints/*.zip` 的 `Length` 求和 |
| 模块验证数 | `Verify130/131/132.log` 第 2 行 |

这些数字会随新增文档/文件变化；本文件记录的是**原始项目档案**在 2026-11-28 的状态。

---

## 5. 时间线来源

- 会话起止：JSONL 首/末 `timestamp`；
- 每轮时间：本机文件修改时间（`ResumeN.md`、`VerifyN.log`、checkpoint 时间）；
- 阶段划分：按主题归并，不严格等于连续编号；
- 数值夹界：`Tube27.md`、`Screw27.md`、`CausalBox22.py`、`SeamTube26.md`。

---

## 6. 为什么不上传原始转录

1. **体积**：约 73 MB JSONL，压缩后仍大；
2. **隐私**：包含环境上下文、内部续跑提示、可能的本地路径；
3. **可读性**：转录是 33,098 行事件流，不适合作为 GitHub 文档；
4. **可替代性**：本仓库保留了每轮 `ResumeN.md`、`RESEARCH-STATE.md`、`Verify` 日志和源码，足以复核研究轨迹。

如果未来需要公开转录，建议先做：

- 删除环境上下文、内部 goal 提示、个人路径；
- 只保留人类指令和助手最终回复；
- 对涉及未发表数据/合作者的内容做审查。

---

## 7. 可核对清单

- [ ] 会话 ID 与 `session_index.jsonl` 中的 “查找三维 Ising 模型解析解” 一致；
- [ ] `turn_context` 模型为 `gpt-6.2-astra`；
- [ ] 起止时间与 JSONL 首/末 `timestamp` 一致；
- [ ] 87/138/429/19 的计数口径见第 2 节；
- [ ] Token 总量与最后一条 `token_count` 一致；
- [ ] 文件统计排除 `checkpoints/`、`__pycache__/`；
- [ ] 364 个 ZIP、793.8 MB 与本机 `checkpoints/` 一致。

---

## 8. 引用建议

若引用本仓库的执行规模，请写：

> “该研究由本机 Codex Desktop 中的 GPT-6.2 Astra 在 2026-11-26 至 2026-11-28 的单一长会话中完成，共 132 轮、87 条人类指令、19 次上下文压缩；会话 ID 01a217e2-732b-7f52-8ce6-20d279b8cf71。”

不要写成“GPT-6.2 独立证明了……”。模型是执行者；问题、验证标准和方向由人类设定，且所有数学结论仍需外部复核。
