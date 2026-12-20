# 调用结束以后，哪些事实可以直接用

这份记录供写 Lean 程序和证明的人查阅。下面的例子来自独立库，入口可以从
[作者接口](../../ComplexityDocs/Verification/AuthorImport.lean)开始。
后续章节分别导入了例子本身需要的程序和数学定义。

## 1. 同一辅助函数调三次，要列三套定理吗

[交替遍历](../../../Examples/Language/AlternatingBudget.lean)先改左段，再改右段，
最后再改左段。第一次的左段模型是 `a`，最后一次是 `updated cap a`。
作者证明两段不相交，并给出入口内容。正确性路径只需指定一次
`boundedMap_total_frame`。资源路径另给 `boundedMap_workDepth`。
两边都在实际调用点，根据本次参数和堆检查契约。

```lean
source_path +local calls [boundedMap_total_frame] via imports.Implementation.embedding
```

这里仍然有明确的选择边界。若两个不同后置条件都适用，工具会要求作者指定。
调用编号相等也不能代替函数表之间的嵌入证明。
[同一函数多次递归](../../../Examples/Language/SegmentBeats/Machine/VisitBudget.lean)
时，也可以把已经证出的求值等式交给资源证明。左右子调用在不同堆上发生，
每个调用还需要自己的资源证书。

## 2. 不知道两个视图是否重叠，读到的是什么

[两次条件更新](../../ComplexityDocs/Verification/CallFamilies.lean)从两个入口读值
`a` 和 `b` 开始。第一次把左单元降到 `min a v`。右边此时的内容取决于
两个对象编号和绝对位置是否相等。相等时是 `min a v`，否则是 `b`。
这个条件表达式可以直接成为第二次调用的输入。最终作者还要证明关于
`min` 的等式，并合并两次修改的范围。

[混合写入](../../ComplexityDocs/Verification/PointReads.lean)在这个过程中插入
布尔单元的写入或一次辅助调用。前者能沿用不同单元类型的保持定理。
后者需要真实的修改范围和分离证明。没有这样的依据，读值不会凭空跨过中间堆。
已知某个视图的句柄没有变化也不够。

## 3. 返回值必须留在正确性结论里，但可以从成本里消掉吗

[连续两次更新](../../ComplexityDocs/Verification/CallPrices.lean)中，辅助函数
只承诺 `n < cap`，没有告诉调用者 `cap` 是多少。数组内容依赖这个值，
第二次遍历的成本却只用到数组长度。这里可以写

```lean
ram_source_calls +local using [raised, incCost, boundedMap_total_frame, boundedMap_workDepth]
  via imports.Implementation.embedding simp [Array.size_map]
```

尺寸等式必须在这个局部返回值离开作用域之前使用。工具只改工作量和深度公式，
后置条件保留两次更新、实际的 `cap` 和未修改区域。
[另一次检查](R91-probe.md)里，第一次扫描的结果决定第二次扫描的长度。
即使两次都不写堆，第二次的匹配数也可能变化。这时消去变量需要额外的数学结论。
只证明了工作量的等式，仍可能缺少深度论证。

## 4. 正确性和成本是否还要各做一遍归纳

要看第一份证明留下了什么。[Splay 旋转](../../../Examples/Language/Splay/RotationTree.lean)
保留求值、树的表示和局部修改范围。[递归分支](../../../Examples/Language/Splay/CorrectnessLeft.lean)
可以把这几类观察直接组合。树的有序性、索引安全、表示关系和摊还势能不等式
仍然属于作者的数学证明。只给出查询返回值，不能确定执行成本。

[区间更新](../../../Examples/Language/SegmentBeats/Execution.lean)中，作者在
`Visit.measured` 里处理剪枝、下推、两次子调用和合并。这个证书已经记录了
工作量和内部调用深度。对同一入口，[条件上界](../../../Examples/Language/SegmentBeats/Machine/VisitBudget.lean)
可以写成 `ram_from_measurement using run.measured`。这里复用的是已证执行。
若只给 `FunctionTotal`，这一步没有足够的依据。

[递归扫描](../../ComplexityDocs/Verification/WorkDepth.lean)的工作量可以按停止费用
加匹配次数乘单次费用来写。[修改辅助函数的收费](../../ComplexityDocs/Verification/CurrentCalls.lean)
时，也可以直接写原预算加一项。工具会把函数入口初始化的两条指令计入比较。
缺少一次调用的价格、少算一次停止检查或低估栈深度，都会留下具体的义务。

## 5. 能否据此断言在给定机器上一定跑得出来

还要检查实际启动条件。[后缀自动机](../../ComplexityDocs/Verification/FromMeasurement.lean)
展示了在一个足够大的字宽上证明条件成本，以及在给定较小字宽上被拒绝的区别。
实际执行固定了字宽、堆、栈、放置和入口。证明条件成本时用过的另一个字宽
无法替代它。

[Splay 完整查询序列](../../../Examples/Language/Splay/Complete/Result.lean)
处理固定键集合上的命中和未命中。统计包括每次预装载调用的进入、返回和停机。
外部调度和最初装载在计价范围之外。[已记录的访问](../../ComplexityDocs/Verification/RecordedSpace.lean)
按实际执行的时长对应地址覆盖，复用的地址不重复计数。这个界也没有声称
统计了每一时刻仍然存活的所有对象。
