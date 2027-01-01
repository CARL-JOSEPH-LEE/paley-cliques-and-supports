module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Mathlib
public import Conjectures.ArxivProblems.PowerCliqueSpectrum

@[expose] public section

namespace PowerApplication

/-- Membership in the set of subsequential limits as the odd prime power
tends to infinity. Finite fields of a fixed order are isomorphic. -/
def cluster (a : ℕ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ a ∣ q+1 ∧ B ≤ q ∧
    ∃ (E : Type) (_ : Field E) (_ : Fintype E), Fintype.card E = q^2 ∧
    ∃ S : Finset E,
      let C := fun A : Finset E => ∀ u ∈ A, ∀ v ∈ A, ∃ z : E, z^a = u-v
      C S ∧ (∀ A, C A → S ⊆ A → A = S) ∧ dist x ((S.card:ℝ)/q) < ε

lemma metric {a k t n q : ℕ} (ha : 2 ≤ a) (hk : 0 < k) (hq : 0 < q)
    (h : k * Nat.dist (a^t*n) q ≤ a^t*q) :
    dist ((n:ℝ)/q) ((1/(a:ℝ))^t) ≤ 1/(k:ℝ) := by
  have h₁ : k*(a^t*n) ≤ k*q + a^t*q := by
    unfold Nat.dist at h
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub] at h
    omega
  have h₂ : k*q ≤ k*(a^t*n) + a^t*q := by
    unfold Nat.dist at h
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub] at h
    omega
  rw [Real.dist_eq,abs_le,div_pow,one_pow]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have h₁' : k*((a:ℝ)^t*n) ≤ k*(q:ℝ) + a^t*q := by exact_mod_cast h₁
  have h₂' : k*(q:ℝ) ≤ k*((a:ℝ)^t*n) + a^t*q := by exact_mod_cast h₂
  have ha' : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  constructor <;> field_simp <;> linarith only [h₁',h₂']

lemma cofinal {a : ℕ} (ha : 2 ≤ a) (B : ℕ) :
    ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ a ∣ q+1 ∧ B ≤ q ∧
    ∃ (E : Type) (_ : Field E) (_ : Fintype E), Fintype.card E = q^2 := by
  classical
  let _ : NeZero a := ⟨by omega⟩
  obtain ⟨q,⟨hp,he⟩,hb⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod a))).exists_gt (B+2)
  let _ : Fact (Nat.Prime q) := ⟨hp⟩
  let _ := Fintype.ofFinite (GaloisField q 2)
  refine ⟨q,hp.isPrimePow,Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega)),
    (ZMod.natCast_eq_zero_iff _ _).mp ?_,by omega,
    GaloisField q 2,inferInstance,inferInstance,?_⟩
  · rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel]
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]

lemma directions {a q : ℕ} (ha : 2 ≤ a) (hd : a ∣ q+1) (hb : 3*a ≤ q) :
    ∃ d, 3 ≤ d ∧ a*d = q+1 := by
  obtain ⟨d,hd⟩ := hd
  exact ⟨d,Nat.le_of_mul_le_mul_left (by rw [← hd,mul_comm a 3];omega) (by omega),hd.symm⟩

end PowerApplication

open PowerApplication

/-- The first converse in the paragraph after Martin and Yip,
Conjecture 6.4, with no restriction on the fixed index. -/
theorem PowerApplication.martin_yip_quadratic {a : ℕ} (ha : 2 ≤ a) (x : ℝ) :
    cluster a x ↔ x ∈ insert (0:ℝ) (Set.range (fun t : ℕ => (1/(a:ℝ))^t)) := by
  classical
  have h : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : (0:ℝ) ≤ 1/a) (by rw [one_div]; exact inv_lt_one_of_one_lt₀ h)
  have hprec (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ, 0 < k ∧ 1/(k:ℝ) < ε/2 := by
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (half_pos hε)
    exact ⟨n+1,Nat.succ_pos _,by push_cast;exact hn⟩
  constructor
  · intro hx
    rw [← ht.isCompact_insert_range.isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨k,hk,hsmall⟩ := hprec ε hε
    obtain ⟨Q,hQ⟩ := Conjectures.ArxivProblems.PowerCliqueSpectrum k hk
    obtain ⟨q,hq,ho,hd,hB,E,f,g,hE,S,hC,hM,hn⟩ := hx (ε/2) (half_pos hε) (Q + 3*a)
    let _ := f
    let _ := g
    obtain ⟨d,hd,he⟩ := directions ha hd (by omega)
    obtain ⟨t,hc⟩ := (hQ q hq (by omega) E hE a d ha hd he).1 S ⟨hC,hM⟩
    have he := metric ha hk (Nat.zero_lt_one.trans hq.one_lt) hc
    refine ⟨(1/(a:ℝ))^t,Set.mem_insert_of_mem _ (Set.mem_range_self t),?_⟩
    exact (dist_triangle _ ((S.card:ℝ)/q) _).trans_lt (by linarith)
  intro hx ε hε B
  obtain ⟨t,ht'⟩ : ∃ t : ℕ, dist x ((1/(a:ℝ))^t) < ε/2 := by
    rcases Set.mem_insert_iff.mp hx with rfl|⟨t,rfl⟩
    · obtain ⟨t,ht'⟩ := (Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε)).exists
      exact ⟨t,by rwa [dist_comm]⟩
    exact ⟨t,by rw [dist_self];exact half_pos hε⟩
  obtain ⟨k,hk,hsmall⟩ := hprec ε hε
  obtain ⟨Q,hQ⟩ := Conjectures.ArxivProblems.PowerCliqueSpectrum k hk
  obtain ⟨q,hq,ho,hd,hB,E,f,g,hE⟩ := cofinal ha (Q+B+3*a)
  let _ := f
  let _ := g
  obtain ⟨d,hd',he'⟩ := directions ha hd (by omega)
  obtain ⟨S,⟨hC,hM⟩,hc⟩ := (hQ q hq (by omega) E hE a d ha hd' he').2 t
  have he := metric ha hk (Nat.zero_lt_one.trans hq.one_lt) hc
  rw [dist_comm] at he
  refine ⟨q,hq,ho,hd,by omega,E,f,g,hE,S,hC,hM,?_⟩
  exact (dist_triangle _ ((1/(a:ℝ))^t) _).trans_lt (by linarith)
