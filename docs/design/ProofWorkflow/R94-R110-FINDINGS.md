# 已经写过程序，为什么还要再描述一次递归

从 [R94](R94.md) 到 [R110](R110.md)，最关键的变化是可以把一条
成功调用的等式直接交给 Lean 做归纳。入口是
[`induction success using P.f.induct_eval`](../../ComplexityDocs/Verification/SourceInduction.lean)。
分支、读写结果、子调用和递归假设由程序决定。作者通过目标选择要证的性质。

## 1. 先看一个容易写错的地方

[区间最大值](../../../Examples/Language/PeakInduction.lean)先算左半段，
再算右半段。设调用前的堆为 `h`，左边返回的堆为 `k`，右边返回的堆为
`f`。看递归分支时，生成定理已经给出了这些事实。

| 事实 | 输入堆 | 输出堆 | 证据 |
| --- | --- | --- | --- |
| 左半段 | `h` | `k` | 子调用等式和左归纳假设 |
| 右半段 | `k` | `f` | 子调用等式和右归纳假设 |
| 返回较大的结果 | `h` | `f` | 实际比较的结果和本次调用等式 |

区间最大值只读数组，最终能证出 `k = h`。如果一开始就让右归纳假设
使用 `h`，同一条规则放到原地修改的程序上就错了。这里保留了证明
`k = h` 的责任。第二次做资源归纳时，作者把左子调用等式交给已证的
`peak_of_success`，直接取回右边需要的数组事实。

这也说明如何区分三个命题。

* `peak_terminates` 通过区间缩小，在合法输入上构造第一次成功的证据。
* `peak_of_success` 与 `measured_of_success` 分别选取语义和资源目标。
  两次归纳共用同一份程序结构。子调用费用要相加，栈深取较大者再算本层。
* `execute_by_induction` 在给定合法启动状态后，把返回值、堆、最大值、
  游标和机器步数上界落在同一次执行上。

## 2. 真正发生写入时，哪些工作消失了

[Segment Tree Beats](../../../Examples/Language/SegmentBeats/Induction.lean)
的分裂路径包括两次下推、两次递归和一次合并。证明某次更新保持子树以外的
读结果时，不再需要事先构造 `Visit`。作者给出哪些下标属于子树、视图如何
映射到绝对地址、子树之间的包含关系，以及辅助函数每次写到哪里。生成定理
提供真正发生的调用链。

[原有的表示证明](../../../Examples/Language/SegmentBeats/Bridge.lean)现在
从左右子调用的成功等式取得各自的保持性质，最后再从整个调用取得对调用者的
保证。递归构造无需额外携带对任意外部行的断言。公开的 `Rep.visit`
结论保持原样。访问数、深度、算术范围和树表示仍由原有数学证明建立。

[Splay](../../../Examples/Language/Splay/Induction.lean) 的 14 条返回路径
共用同一套保持性证明。作者提供两个旋转的影响范围和两种写入的组合规则，
无需为这项性质重写两层搜索下降。一个实际成功的例子让键与左孩子共享
存储，旋转后键确实变了。因此把保持性投影到键数组上时，必须有分离证据。
树序、访问引理、势函数和摊还界仍是额外的数学问题。

## 3. 引擎复用了什么

`source_program` 生成类型化函数表。它的动作是对 `Program.eval` 的观察。
Lean 对一个单独写出的递归数学函数做归纳时，追踪的是那个函数的定义。
这里用已有的 [`Exec` 归纳原理](../../../Complexity/Language/Verification/CallInduction.lean)
取得可达调用上的假设，用[路径规则](../../../Complexity/Language/Verification/PathEvidence.lean)
恢复实际分支，然后由[生成器](../../../Complexity/Language/Syntax/Induction.lean)
按需构造普通的 Lean 定理。生成的证明项需要通过内核检查。

此前的接口继续适用。拿到成功等式只想看一层，可以用
[`source_trace`](../../ComplexityDocs/Verification/SourceTrace.lean)。
已有辅助函数契约时，按实际入口选取
[测量与调用证据](../../ComplexityDocs/Verification/MeasuredCalls.lean)。
编译后的固定费用可以由 [`body_toll%`](../../ComplexityDocs/Verification/BodyToll.lean)
给出。[摊还转移](../../ComplexityDocs/Verification/Amortized.lean)接收已证的
局部势能不等式。[机器启动](../../ComplexityDocs/Verification/PairedLaunch.lean)
仍需合法的字宽、容量、布局和地址范围。

## 4. 现在仍然麻烦的地方

* [循环与临时空间](../../../Examples/Language/ControlInduction.lean)能区分
  正常退出和提前返回，释放临时空间前的安全检查也会保留。循环内调用次数
  取决于输入。当前定理给出循环执行和可达迭代上的假设，作者仍要拆出
  某一轮的条件、执行和局部绑定。这个例子里正数分支第一轮就返回，
  多轮前缀由一般引理处理。后续的 [R111](R111.md) 已把到达最后一轮的证明
  封装为 `run.loop_invariant`。[多轮实例](../../../Examples/Language/IterationInduction.lean)
  让每一步的下一下标取决于递归返回值，正常退出和提前返回共用一份不变量保持证明。
  作者仍须描述循环头的状态，解出循环体内的基本操作并证明下降。
* 普通辅助调用有等式。只有当前表项的直接递归调用得到归纳假设。
  同时对多个相互递归的表项指定不同性质还缺少公开接口。
* 多个独立条件顺序出现时，静态路径数可能快速增加。定理按需生成，
  首次使用复杂函数仍可能有明显的生成和检查成本。
* [反例](../../../Examples/Language/InductionChecks.lean)覆盖无条件递归、
  越界、错误堆和字宽。成功归纳不会替作者证明初始调用终止，
  也无法只凭最终返回值倒推出复杂度。
* [R105 的输入设计](R105.md)仍在设计阶段。优先完成了从现有程序生成归纳原理，
  未把输入布局推导计入已交付能力。
