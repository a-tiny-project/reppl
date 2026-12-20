module

meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data.Digits

def get (base word i : Nat) := word / base ^ i % base

def put (base word i digit : Nat) :=
  let place := base ^ i
  word % place + place * (digit + base * (word / place / base))

variable {base word i digit j : Nat}

theorem atPlace (pos : 0 < base) :
    put base word i digit / base ^ i = digit + base * (word / base ^ i / base) := by
  have p : 0 < base ^ i := Nat.pow_pos pos
  rw [put, Nat.add_mul_div_left _ _ p, Nat.div_eq_of_lt (Nat.mod_lt _ p), Nat.zero_add]

theorem above (pos : 0 < base) (small : digit < base) (lt : i < j) :
    put base word i digit / base ^ j = word / base ^ j := by
  obtain ⟨q, eq⟩ := Nat.pow_dvd_pow base (show i + 1 ≤ j from lt)
  rw [eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul word,
    ← Nat.div_div_eq_div_mul, atPlace pos, Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt small, Nat.zero_add, Nat.div_div_eq_div_mul word]

theorem below (lt : j < i) : get base (put base word i digit) j = get base word j := by
  have divides := Nat.pow_dvd_pow base (show j + 1 ≤ i from lt)
  rw [Nat.pow_succ] at divides
  unfold get
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self word,
    ← Nat.mod_mod_of_dvd (put base word i digit) divides, put,
    Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_mod_of_dvd _ divides]

@[trust_claim] theorem get_put (pos : 0 < base) (small : digit < base) :
    get base (put base word i digit) j = if j = i then digit else get base word j := by
  rcases Nat.lt_trichotomy j i with lt | rfl | gt
  · rw [ite_eq_right (Nat.ne_of_lt lt), below lt]
  · rw [ite_eq_left rfl, get, atPlace pos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  · rw [ite_eq_right (Nat.ne_of_gt gt), get, above pos small gt]
    rfl

@[trust_claim] theorem put_lt (pos : 0 < base) (small : digit < base) (lt : i < j) (fits : word < base ^ j) :
    put base word i digit < base ^ j := by
  have bound : put base word i digit / base ^ j < 1 := by
    rw [above pos small lt, Nat.div_eq_of_lt fits]
    decide
  simpa using (Nat.div_lt_iff_lt_mul (Nat.pow_pos pos)).mp bound

end RePPL.Ch.Data.Digits
