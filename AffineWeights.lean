module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Mathlib
public import Conjectures.ArxivProblems.PaleyJointWeights

@[expose] public section

namespace JointApplication

open PaleyModes Finset
open scoped Classical

lemma dimension {I : Type*} {r t : ℕ} {g : I → Fin r → ℂ}
    (h : Submodule.span ℂ (Set.range g) = ⊤)
    (a : Fin t → Fin r → ℂ) (b : Fin t → I → ℤ)
    (he : g = fun x => ∑ i, (b i x:ℂ) • a i) : r ≤ t := by
  have ha : Submodule.span ℂ (Set.range a) = ⊤ := by
    rw [eq_top_iff,← h,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  have := finrank_range_le_card (R := ℂ) a
  rw [Set.finrank,ha,finrank_top,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at this
  exact this

lemma drop {E : Type*} [Fintype E] {r : ℕ} {f : Option E → Fin r → ℂ}
    (hf : f none = 0) :
    Submodule.span ℂ (Set.range fun x => f (some x)) = Submodule.span ℂ (Set.range f) ∧
    (marks fun x => f (some x)).card = (marks f).card := by
  classical
  constructor
  · apply le_antisymm (Submodule.span_mono (by rintro _ ⟨x,rfl⟩;exact ⟨some x,rfl⟩))
    rw [Submodule.span_le]
    rintro _ ⟨_|x,rfl⟩
    · rw [hf]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨x,rfl⟩
  have he : (marks fun x => f (some x)).image some = marks f := by
    ext i
    cases i <;> simp [hf]
  rw [← he,card_image_of_injective _ (Option.some_injective _)]

/-- Exact affine joint support on the diagonal. No minimum-generator
condition appears, and the prescribed adjacency sign is unchanged. -/
theorem affine_diagonal (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime → Odd p →
      ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = p^2 →
      ∀ e : ℤ, PM e →
      let L := fun f : E → Fin r → ℂ =>
        Submodule.span ℂ (Set.range f) = ⊤ ∧ ∀ j x,
          2 * ∑ y ∈ univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y j =
            ((e:ℂ)*p-1)*f x j
      (∀ f, L f → r*(p+2-r) ≤ (marks f).card) ∧
        ∃ f, L f ∧ (marks f).card = r*(p+2-r) := by
  classical
  obtain ⟨N,hm⟩ := Conjectures.ArxivProblems.PaleyJointWeights r hr
  refine ⟨N,?_⟩
  intro p hp hp' ho E _ _ hc e he L
  have D : OrderData E p := ⟨hc,hp'.isPrimePow,ho⟩
  obtain ⟨low,F,⟨hF,hspan,_⟩,hz,hsize⟩ := hm p hp hp' ho E hc e he r hr le_rfl
  have hW (g : Option E → Fin r → ℂ) :
      (Finset.univ.filter fun x => g x ≠ 0).card = (marks g).card :=
    congrArg _ (by ext; simp)
  constructor
  · rintro f ⟨h₁,h₂⟩
    let g (x : Option E) := x.elim (0 : Fin r → ℂ) f
    have hh : Submodule.span ℂ (Set.range g) = ⊤ := (drop (f := g) rfl).1.symm.trans h₁
    have hl := low g ⟨?_,hh,fun t h _ a ha => dimension hh a h ha⟩
    · rw [Nat.sub_self,zero_mul,Nat.sub_zero] at hl
      exact hl.trans_eq ((hW g).trans (drop (f := g) rfl).2.symm)
    intro j x
    have hw : Wave p e (fun x => f x j) := (D.equivalence he).mp (h₂ j)
    rw [Fintype.sum_option]
    cases x with
    | none => simpa [g] using D.wave_zero he hw
    | some x => simpa [g,action] using hw x
  refine ⟨fun x => F (some x),⟨(drop hz).1.trans hspan,?_⟩,?_⟩
  · intro j
    apply (D.equivalence he).mpr
    intro x
    have hw := hF j (some x)
    rw [Fintype.sum_option,hz,Pi.zero_apply,mul_zero,zero_add] at hw
    exact hw
  rw [Nat.sub_self,zero_mul,Nat.sub_zero] at hsize
  exact (drop hz).2.trans ((hW F).symm.trans hsize)

end JointApplication
