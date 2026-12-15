import Std
namespace Obstruction
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {V : Type} [DecidableEq V]

set_option linter.unusedSectionVars false

def total : List V → (V → Int) → Int
  | [], _ => 0
  | a :: l, f => f a + total l f

theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    simpa [Int.neg_mul, Int.mul_neg] using this

theorem add (l : List V) (f g : V → Int) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total] at * <;> omega

theorem sub (l : List V) (f g : V → Int) :
    total l (fun i => f i - g i) = total l f - total l g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [total] at * <;> omega

theorem mul (l : List V) (c : Int) (f : V → Int) :
    total l (fun i => c * f i) = c * total l f := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp [total, Int.mul_add] at * <;> omega

theorem mono {l : List V} {f g : V → Int} (h : ∀ i, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => exact Int.le_refl _
  | cons i l ih => simp [total] at *; exact Int.add_le_add (h i) ih

theorem same {l : List V} {f g : V → Int} (h : ∀ i, f i = g i) :
    total l f = total l g := congrArg (total l) (funext h)

theorem const (l : List V) (c : Int) :
    total l (fun _ => c) = (l.length : Int)*c := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp [total, Int.add_mul] at * <;> omega

theorem swap (l m : List V) (f : V → V → Int) :
    total l (fun i => total m (f i)) = total m (fun j => total l (fun i => f i j)) := by
  induction l with
  | nil => change 0 = total m (fun _ => 0); rw [const, Int.mul_zero]
  | cons i l ih =>
    change total m (f i) + total l (fun a => total m (f a)) = total m (fun j => f i j + total l (fun a => f a j))
    rw [add, ih]

def δ (a i : V) : Int := if i = a then 1 else 0

theorem pick {l : List V} (nd : l.Nodup) (a : V) (f : V → Int) :
    total l (fun i => δ a i * f i) = if a ∈ l then f a else 0 := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp nd
    change δ a i * f i + total l (fun j => δ a j * f j) = _
    rw [ih hl]
    by_cases he : i = a
    · subst i; simp [δ, hi]
    · simp [δ, he, Ne.symm he]

/-- Red blocks [A B; B^T C] on two equal vertex sets.
    a is the internal red degree, b the external red degree. -/
structure Layer (V : Type) where
  L : List V
  nd : L.Nodup
  mem : ∀ i : V, i ∈ L
  h : Int
  size : (L.length : Int) = 2*h+1
  a : Int
  b : Int
  A : V → V → Int
  B : V → V → Int
  C : V → V → Int
  binA : ∀ i j, A i j = 0 ∨ A i j = 1
  binB : ∀ i j, B i j = 0 ∨ B i j = 1
  binC : ∀ i j, C i j = 0 ∨ C i j = 1
  diagA : ∀ i, A i i = 0
  diagC : ∀ i, C i i = 0
  symA : ∀ i j, A i j = A j i
  symC : ∀ i j, C i j = C j i
  rowA : ∀ i, total L (A i) = a
  rowC : ∀ i, total L (C i) = a
  rowB : ∀ i, total L (B i) = b
  colB : ∀ j, total L (fun i => B i j) = b

namespace Layer
variable (G : Layer V)

def W (i j : V) := total G.L (fun k => G.A i k * G.A j k + G.B i k * G.B j k)
def X (i j : V) := total G.L (fun k => G.A i k * G.B k j + G.B i k * G.C j k)

/-- On a blue pair, two common non-red positions are the endpoints themselves.
    Subtracting those positions counts precisely the blue pages. -/
def blueW (i j : V) := (total G.L fun k =>
  (1-G.A i k)*(1-G.A j k)+(1-G.B i k)*(1-G.B j k)) - 2
def blueX (i j : V) := (total G.L fun k =>
  (1-G.A i k)*(1-G.B k j)+(1-G.B i k)*(1-G.C j k)) - 2

/-- Necessary tests only: the second layer's internal spines are not needed. -/
def Safe := (∀ i j, i ≠ j →
  (G.A i j = 1 → G.W i j ≤ G.h-1) ∧ (G.A i j = 0 → G.blueW i j ≤ G.h)) ∧
  (∀ i j, (G.B i j = 1 → G.X i j ≤ G.h-1) ∧ (G.B i j = 0 → G.blueX i j ≤ G.h))

def t := G.a + G.b - 2*G.h
def r := G.h - G.a

theorem colA (k : V) : total G.L (fun j => G.A j k) = G.a := by
  rw [← G.rowA k]; apply same; intro j; exact G.symA j k
theorem colC (k : V) : total G.L (fun j => G.C j k) = G.a := by
  rw [← G.rowC k]; apply same; intro j; exact G.symC j k

theorem compW (i j : V) : G.blueW i j = G.W i j - 2*G.t := by
  have e : G.blueW i j = total G.L (fun _ => 2) - total G.L (G.A i) - total G.L (G.A j)
      - total G.L (G.B i) - total G.L (G.B j) + G.W i j - 2 := by
    unfold blueW W; simp only [← sub, ← add]
    congr 1; apply same; intro k; grind
  rw [e, const, G.size, G.rowA, G.rowA, G.rowB, G.rowB]; unfold t; omega

theorem compX (i j : V) : G.blueX i j = G.X i j - 2*G.t := by
  have e : G.blueX i j = total G.L (fun _ => 2) - total G.L (G.A i)
      - total G.L (fun k => G.B k j) - total G.L (G.B i) - total G.L (G.C j) + G.X i j - 2 := by
    unfold blueX X; simp only [← sub, ← add]
    congr 1; apply same; intro k; grind
  rw [e, const, G.size, G.rowA, G.colB, G.rowB, G.rowC]; unfold t; omega

theorem diagonal (i : V) : G.W i i = G.a + G.b := by
  rw [← G.rowA i, ← G.rowB i, ← add]
  apply same; intro j
  have := G.binA i j; have := G.binB i j; grind

theorem sumW (i : V) : total G.L (G.W i) = G.a*G.a + G.b*G.b := by
  unfold W; rw [swap]
  have e (k : V) : total G.L (fun j => G.A i k * G.A j k + G.B i k * G.B j k) =
      G.a * G.A i k + G.b * G.B i k := by
    rw [add, mul, mul, G.colA, G.colB]; grind
  simp only [e]; rw [add, mul, mul, G.rowA, G.rowB]

theorem sumX (i : V) : total G.L (G.X i) = 2*G.a*G.b := by
  unfold X; rw [swap]
  have e (k : V) : total G.L (fun j => G.A i k * G.B k j + G.B i k * G.C j k) =
      G.b * G.A i k + G.a * G.B i k := by
    rw [add, mul, mul, G.rowB, G.colC]; grind
  simp only [e]; rw [add, mul, mul, G.rowA, G.rowB]; grind

theorem within (ok : G.Safe) (i : V) :
    2*G.r*G.r - G.r + G.t*(G.t-1) ≤ G.h := by
  let w := G.h+2*G.t
  have e (j : V) : G.W i j ≤ w - (1+2*G.t)*G.A i j + δ i j * (G.a+G.b-w) := by
    by_cases eq : i = j
    · subst j; rw [G.diagonal, G.diagA]; simp [δ]; omega
    · have hb := ok.1 i j eq
      rw [G.compW] at hb
      simp only [δ, if_neg (Ne.symm eq), w]
      rcases G.binA i j with ha | ha <;> rw [ha] <;> grind
  have h := mono (l := G.L) e
  rw [sumW, add, sub, const, G.size, mul, G.rowA, pick G.nd, if_pos (G.mem i)] at h
  unfold w at h
  unfold t at h
  unfold r t; grind

def EvenCross : Prop := ∀ i j, ∃ z : Int, G.X i j = 2*z

/-- For identical internal circulants, the products A B and B C coincide. -/
theorem even_of_commuting
    (comm : ∀ i j, total G.L (fun k => G.A i k * G.B k j) =
                   total G.L (fun k => G.B i k * G.C k j)) : G.EvenCross := by
  intro i j
  refine ⟨total G.L (fun k => G.B i k * G.C k j), ?_⟩
  unfold X; rw [add, comm]
  have hs : total G.L (fun k => G.B i k * G.C j k) =
      total G.L (fun k => G.B i k * G.C k j) := by
    apply same; intro k; rw [G.symC j k]
  rw [hs]; omega

theorem across (ok : G.Safe) (ev : G.EvenCross) (odd : ∃ z : Int, G.h = 2*z+1)
    (i : V) : G.h ≤ 2*G.r*G.r - 1 - 2*G.t*(G.t-1) := by
  obtain ⟨z, hz⟩ := odd
  have e (j : V) : G.X i j ≤ (G.h - 1 + 2*G.t) - 2*G.t*G.B i j := by
    obtain ⟨y, hy⟩ := ev i j
    have hb := ok.2 i j
    rw [G.compX] at hb
    rcases G.binB i j with ha | ha <;> rw [ha] <;> simp only [Int.mul_one, Int.mul_zero] <;> omega
  have h := mono (l := G.L) e
  rw [sumX, sub, const, G.size, mul, G.rowB] at h
  unfold t at h
  unfold r t; grind

theorem window (ok : G.Safe) (ev : G.EvenCross) (odd : ∃ z : Int, G.h = 2*z+1)
    (i : V) : 1 ≤ G.r ∧ 2*G.r*G.r-G.r ≤ G.h ∧ G.h ≤ 2*G.r*G.r-1 := by
  have := G.within ok i
  have up := G.across ok ev odd i
  rw [Int.mul_assoc 2 G.t (G.t-1)] at up
  have h : 0 ≤ G.t*(G.t-1) := by
    by_cases ht : 1 ≤ G.t
    · exact Int.mul_nonneg (by omega) (by omega)
    · have := Int.mul_nonneg (show 0 ≤ -G.t by omega) (show 0 ≤ 1-G.t by omega)
      grind
  omega

theorem impossible64 (hh : G.h = 63) (ev : G.EvenCross) : ¬ G.Safe := by
  intro ok
  have hv : ∃ i, i ∈ G.L := by
    have := G.size
    cases he : G.L with
    | nil => rw [he] at this; simp at this; omega
    | cons x xs => exact ⟨x, by simp⟩
  obtain ⟨i, _⟩ := hv
  obtain ⟨hp, lo, hi⟩ := G.window ok ev ⟨31, by omega⟩ i
  by_cases he : 6 ≤ G.r
  · have := Int.mul_nonneg (show 0 ≤ G.r-6 by omega) (show 0 ≤ 2*G.r+11 by omega)
    grind
  · have := Int.mul_nonneg (show 0 ≤ 5-G.r by omega) (show 0 ≤ 5+G.r by omega)
    grind


/-- Invariance of finite sums under an involution. -/
theorem reindex (s : V → V) (hs : ∀ i, s (s i) = i) (f : V → Int) :
    total G.L (fun i => f (s i)) = total G.L f := by
  calc
    _ = total G.L (fun i => total G.L (fun j => δ (s i) j * f j)) := by
      apply same; intro i; rw [pick G.nd, if_pos (G.mem (s i))]
    _ = _ := by
      rw [swap]; apply same; intro j
      have eq : total G.L (fun i => δ (s i) j * f j) =
          total G.L (fun i => δ (s j) i * f j) := by
        apply same; intro i
        have e : j = s i ↔ i = s j := by
          constructor
          · intro h; rw [h, hs]
          · intro h; rw [h, hs]
        simp only [δ, e]
      rw [eq, pick G.nd, if_pos (G.mem (s j))]

/-- No pair of equal circulant internal blocks with an arbitrary circulant
    cross block works on 127 + 127 vertices. -/
theorem circulant64 (F : Layer (Fin 127)) (hh : F.h = 63)
    (u v : Nat → Int)
    (ha : ∀ i j, F.A i j = u ((j.val + 127 - i.val) % 127))
    (hb : ∀ i j, F.B i j = v ((j.val + 127 - i.val) % 127))
    (hc : ∀ i j, F.C i j = u ((j.val + 127 - i.val) % 127)) : ¬ F.Safe := by
  apply F.impossible64 hh
  apply F.even_of_commuting
  intro i j
  let s : Fin 127 → Fin 127 :=
    fun k => ⟨(i.val + j.val + 127 - k.val) % 127, Nat.mod_lt _ (by decide)⟩
  have hs (k : Fin 127) : s (s k) = k := by
    apply Fin.ext; simp only [s]; omega
  rw [← F.reindex s hs (fun k => F.B i k * F.C k j)]
  apply same; intro k
  have h1 : (k.val+127-i.val)%127 = (j.val+127-(s k).val)%127 := by
    simp only [s]; omega
  have h2 : (j.val+127-k.val)%127 = ((s k).val+127-i.val)%127 := by
    simp only [s]; omega
  rw [ha, hb, hb, hc, h1, h2, Int.mul_comm]

#print axioms circulant64
#print axioms even_of_commuting
#print axioms within
#print axioms across
#print axioms window
#print axioms impossible64
end Layer
end Obstruction
