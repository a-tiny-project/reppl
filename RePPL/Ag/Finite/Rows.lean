import RePPL.Ag.Finite.Rows.Table
import RePPL.Ag.Finite.Rows.Law
import RePPL.Ag.Finite.Rows.Uniform
import RePPL.Ag.Finite.Rows.Compile

/-! Symbolic rows: a finite block over an outer context, compiled once to
weighted point masses whose outcomes and weights are Church syntax over that
context. `Rows.compile?_sound` states the table's law at every outer input. -/
