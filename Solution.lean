module

public import Mathlib
public import QuadraticLimits
public import Conjectures.ArxivProblems.GeneralizedPaleyStability
public import SecondSupport
public import Conjectures.ArxivProblems.PaleyJointWeights

@[expose] public section

namespace Registry

open Finset
open scoped Classical

/-- Membership in the set of subsequential limits as the odd prime power
tends to infinity. Finite fields of a fixed order are isomorphic. -/
def cluster (a : ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ a ∣ q+1 ∧ B ≤ q ∧
    ∃ (E : Type) (_ : Field E) (_ : Fintype E), Fintype.card E = q^2 ∧
    ∃ S : Finset E,
      let C := fun A : Finset E => ∀ u ∈ A, ∀ v ∈ A, ∃ z : E, z^a = u-v
      C S ∧ (∀ A, C A → S ⊆ A → A = S) ∧ dist x ((S.card:ℝ)/q) < ε

/-- For each fixed index, clique sizes normalized by the subfield order have a discrete family of nonzero limits. -/
theorem power_spectrum {a : ℕ} (ha : 2 ≤ a) (x : ℝ) :
    cluster a x ↔ x ∈ insert (0:ℝ) (Set.range (fun t : ℕ => (1/(a:ℝ))^t)) := PowerApplication.martin_yip_quadratic ha x

/-- Above the stated size threshold, a normalized maximal power clique is the subfield
or the exceptional subfield specified by the unique possible index in I.
Here d counts the allowed directions and m is the power exponent. -/
theorem large_cliques :
    ∀ (E : Type*) [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p]
      (n m d : ℕ), Fintype.card E = (p^n)^2 → 2 ≤ m → 3 ≤ d → m*d = p^n+1 →
    let I : Set ℕ := {k | 0 < k ∧ (∃ a : ℕ, 0 < a ∧ n = k*(2*a+1)) ∧
      p^k+1 ∣ d ∧ 2*d ≤ (p^k)^2+2}
    let C := fun S : Finset E => ∀ x ∈ S, ∀ y ∈ S, ∃ z : E, z^m = x-y
    let F := fun (S : Finset E) (r : ℕ) => S.card = r ∧ ∀ z, (z ∈ S ↔ z^r = z)
    I.Subsingleton ∧ ∀ S : Finset E, (0:E) ∈ S → (1:E) ∈ S →
      ((C S ∧ (∀ T, C T → S ⊆ T → T = S) ∧ 2*d ≤ S.card+2) ↔
        F S (p^n) ∨ ∃ k ∈ I, F S ((p^k)^2)) := Conjectures.ArxivProblems.GeneralizedPaleyStability

/-- The two smallest distinct nonzero support sizes in either affine eigenspace at prime-square order are p+1 and 2p−2. -/
theorem second_support {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q)
    (E : Type*) [Field E] [Fintype E] (hE : Fintype.card E = q^2)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    let W : Set ℕ := {n | ∃ f : E → ℂ, f ≠ 0 ∧
      (∀ x, 2 * ∑ y ∈ univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y =
        ((e:ℂ)*q-1)*f x) ∧ (univ.filter fun x => f x ≠ 0).card = n}
    IsLeast W (q+1) ∧ IsLeast (W \ {q+1}) (2*q-2) := PaleyApplication.second_support hp hq E hE e he

/-- For sufficiently large odd primes the least joint support at fixed generator
threshold k and dimension r is k(p+2−k) − (k−r)(k−r+1). C is the conference
matrix, M describes the basic signed modes and W counts nonzero rows. -/
theorem joint_weights :
    ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → Odd p →
    ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = p^2 →
    ∀ e : ℤ, e = 1 ∨ e = -1 → ∀ r : ℕ, 1 ≤ r → r ≤ k →
    let C := fun x y : Option E =>
      x.elim (y.elim (0:ℤ) (fun _ => 1))
        (fun u => y.elim 1 (fun v => quadraticChar E (u-v)))
    let M := fun h : Option E → ℤ =>
      (∀ x, h x ≠ 0 → h x = 1 ∨ h x = -1) ∧
      (Finset.univ.filter fun x => h x ≠ 0).card = p+1 ∧
      ∀ x, ∑ y, C x y * h y = e * p * h x
    let W := fun f : Option E → Fin r → ℂ => (Finset.univ.filter fun x => f x ≠ 0).card
    let H := fun f : Option E → Fin r → ℂ =>
      (∀ j x, ∑ y, (C x y : ℂ) * f y j = (e:ℂ) * p * f x j) ∧
      Submodule.span ℂ (Set.range f) = ⊤ ∧
      ∀ t : ℕ, ∀ h : Fin t → Option E → ℤ, (∀ i, M (h i)) →
        ∀ a : Fin t → Fin r → ℂ, f = (fun x => ∑ i, (h i x:ℂ) • a i) → k ≤ t
    let m := k*(p+2-k) - (k-r)*(k-r+1)
    (∀ f, H f → m ≤ W f) ∧ (∃ f, H f ∧ f none = 0 ∧ W f = m) := Conjectures.ArxivProblems.PaleyJointWeights

end Registry
