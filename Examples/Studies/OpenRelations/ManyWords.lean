module

public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations.ManyWords

def text (n : Nat) : String :=
  let lines := (List.range n).map fun i => s!"? a w{i} b\n"
  "a p b | c\n" ++ String.join lines ++ "? a z "

structure Forecast where
  evidence : Rat
  oneHop : Rat
  answerB : Rat
  deriving Repr

private def moment (sign : Rat) (k : Nat) : Rat := Id.run do
  let mut coeff := (1/2 : Rat)^k
  let mut sum := coeff
  for r in [1:k+1] do
    coeff := coeff * (k+1-r : Nat) / r * sign * (7/8)
    let d := (2 : Rat)^(r+1)
    sum := sum + coeff * d / (d^2 - 1)
  return sum

private def joint (sign : Rat) (n : Nat) : Forecast := Id.run do
  let moments := Array.ofFn fun i : Fin (n+2) => moment sign i.val
  let mut z : Array Rat := #[1]
  for k in [1:n+2] do
    let mut mass := 0
    for i in [:k] do mass := mass + z[i]! * moments[k-i]!
    z := z.push (mass / k)
  let mut first := 0
  for i in [:n+1] do
    first := first + z[n-i]! * (1/2 + sign * (7/32))^i
  return ⟨z[n]!, first / (2 * (n+1 : Rat)), z[n+1]!⟩

def forecast (n : Nat) : Forecast :=
  let b := joint 1 n
  let c := joint (-1) n
  let total := b.evidence + c.evidence
  ⟨total/2, (b.oneHop + c.oneHop)/total, (b.answerB + c.answerB)/total⟩

end Examples.Studies.OpenRelations.ManyWords
