module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Mathlib
public import Conjectures.ArxivProblems.PaleySupportGap

@[expose] public section

namespace PaleyApplication

open Finset
open scoped Classical

/-- Only the public theorem, and no internal declarations from its proof,
are used in the determination of both order statistics. -/
theorem second_support {q : ℕ} (hp : q.Prime) (hq : 5 ≤ q)
    (E : Type*) [Field E] [Fintype E] (hE : Fintype.card E = q^2)
    (e : ℤ) (he : e = 1 ∨ e = -1) :
    let W : Set ℕ := {n | ∃ f : E → ℂ, f ≠ 0 ∧
      (∀ x, 2 * ∑ y ∈ univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y =
        ((e:ℂ)*q-1)*f x) ∧ (univ.filter fun x => f x ≠ 0).card = n}
    IsLeast W (q+1) ∧ IsLeast (W \ {q+1}) (2*q-2) := by
  classical
  intro W
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨h,⟨f,⟨h₀,h₁⟩,hs⟩,⟨g,⟨hg,hg'⟩,ht⟩⟩ :=
    Conjectures.ArxivProblems.PaleySupportGap q hp.isPrimePow ho E hE e he
  have step (n : ℕ) (hw : n ∈ W) (hn : n < 2*q-2) : n = q+1 := by
    obtain ⟨w,hw',ha,rfl⟩ := hw
    obtain ⟨c,u,b,hu,hb,_,hw⟩ := (h w).mp ⟨⟨hw',ha⟩, Or.inr ⟨hp,hn⟩⟩
    let S := univ.filter (fun t => w t ≠ 0)
    let R := Polynomial.nthRootsFinset (q+1) (1:E)
    have hm (z : E) : c + u*z ∈ S ↔ z ∈ R := by
      unfold S R
      rw [mem_filter,hw,add_sub_cancel_left,
        mul_div_cancel_left₀ _ hu,Polynomial.mem_nthRootsFinset (by omega)]
      by_cases hz : z^(q+1) = 1
      · by_cases ha : z^((q+1)/2) = 1 <;> simp [hz,ha,hb]
      simp [hz]
    have heq : S = R.image (fun z => c+u*z) := by
      ext z
      constructor
      · intro h'
        have H : c+u*((z-c)/u) = z := by rw [mul_div_cancel₀ _ hu,add_sub_cancel]
        exact mem_image.mpr ⟨_, (hm _).mp (H.symm ▸ h'),H⟩
      intro hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (hm _).mpr ht
    have hi : Function.Injective (fun z => c+u*z) :=
      fun _ _ h' => mul_left_cancel₀ hu (add_left_cancel h')
    change S.card = q+1
    rw [heq,card_image_of_injective _ hi]
    obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
    have hh : orderOf a = (q-1)*(q+1) := by
      rw [ha,Nat.card_units,Nat.card_eq_fintype_card,hE,pow_two,Nat.sub_mul]
      simp only [one_mul,Nat.mul_add,mul_one]
      omega
    have ho' : orderOf (a.val ^ (q-1)) = q+1 := by
      rw [orderOf_pow_of_dvd (by omega) (by rw [orderOf_units,hh]; exact dvd_mul_right _ _),
          orderOf_units,hh,Nat.mul_div_cancel_left _ (by omega)]
    exact (ho' ▸ IsPrimitiveRoot.orderOf (a.val^(q-1)) :
      IsPrimitiveRoot (a.val^(q-1)) (q+1)).card_nthRootsFinset
  refine ⟨⟨⟨f,h₀,h₁,hs⟩,?_⟩,⟨⟨⟨g,hg,hg',ht⟩,?_⟩,?_⟩⟩
  · intro n hw
    by_contra! hn
    have := step n hw (by omega)
    omega
  · exact fun h' => (show 2*q-2 ≠ q+1 by omega) h'
  intro n hw
  exact le_of_not_gt fun hn => hw.2 (step n hw.1 hn)

end PaleyApplication
