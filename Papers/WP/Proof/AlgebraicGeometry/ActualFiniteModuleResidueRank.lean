import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Constructible
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Constructibility of dimensions of the actual residue tensor product
of a finite module, from finite generators and the support of their cokernel. -/

noncomputable section
set_option autoImplicit false

open TensorProduct TopologicalSpace Topology

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The dimension after tensoring the actual finite module with the original
residue field at the given prime. -/
def actualFiniteModuleResidueRank (p : PrimeSpectrum R) : ℕ :=
  Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M)

private theorem actualResidueRank_spanningLifts (p : PrimeSpectrum R) :
    ∃ w : Fin (actualFiniteModuleResidueRank R M p) → M,
      Submodule.span p.asIdeal.ResidueField
        (Set.range fun i ↦ (1 : p.asIdeal.ResidueField) ⊗ₜ[R] w i) = ⊤ := by
  classical
  let K := p.asIdeal.ResidueField
  let u := TensorProduct.mk R K M 1
  have hSpan : Submodule.span K (Set.range u) = ⊤ := by
    have h := Submodule.baseChange_span (R := R) K (Set.univ : Set M)
    rw [Submodule.span_univ, Submodule.baseChange_top, Set.image_univ] at h
    exact h.symm
  have h := Submodule.exists_fun_fin_finrank_span_eq K (Set.range u)
  rw [hSpan, finrank_top] at h
  obtain ⟨v, hv, hs, _⟩ := h
  choose w hw using hv
  have hFun : (fun i ↦ (1 : K) ⊗ₜ[R] w i) = v := funext hw
  refine ⟨w, ?_⟩
  change Submodule.span K (Set.range (fun i : Fin (Module.finrank K (K ⊗[R] M)) ↦
    (1 : K) ⊗ₜ[R] w i)) = ⊤
  rw [hFun, hs]

private theorem actualResidueRank_cokernel_support {n : ℕ} (w : Fin n → M)
    (q : PrimeSpectrum R) :
    let f := Finsupp.linearCombination R w
    q ∉ Module.support R (M ⧸ LinearMap.range f) ↔
      Function.Surjective (f.baseChange q.asIdeal.ResidueField) := by
  let K := q.asIdeal.ResidueField
  let f := Finsupp.linearCombination R w
  let C := LinearMap.range f
  have hE₀ : Function.Exact f C.mkQ := by rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hE : Function.Exact (f.baseChange K) (C.mkQ.baseChange K) :=
    lTensor_exact K hE₀ C.mkQ_surjective
  have hS : Function.Surjective (C.mkQ.baseChange K) :=
    LinearMap.baseChange_surjective K C.mkQ_surjective
  change q ∉ Module.support R (M ⧸ C) ↔ Function.Surjective (f.baseChange K)
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  constructor
  · intro h x
    exact (hE x).mp (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hS a
    obtain ⟨y, rfl⟩ := hS b
    exact ((hE x).mpr (h x)).trans ((hE y).mpr (h y)).symm

/-- The rank sublevel of the actual residue tensor product of a finite
module is open, over any commutative ground ring. -/
theorem isOpen_actualFiniteModuleResidueRank_le (n : ℕ) :
    IsOpen {p : PrimeSpectrum R | actualFiniteModuleResidueRank R M p ≤ n} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨w, hSpan⟩ := actualResidueRank_spanningLifts R M p
  let m := actualFiniteModuleResidueRank R M p
  let f := Finsupp.linearCombination R w
  let C := LinearMap.range f
  let K := p.asIdeal.ResidueField
  have hSurj : Function.Surjective (f.baseChange K) := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hSpan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨(1 : K) ⊗ₜ[R] Finsupp.single j 1, by
      simp [f, LinearMap.baseChange_tmul, Finsupp.linearCombination_single]⟩
  let U := (Module.support R (M ⧸ C))ᶜ
  have hU : IsOpen U := by
    change IsOpen (Module.support R (M ⧸ C))ᶜ
    rw [Module.support_eq_zeroLocus]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hpU : p ∈ U := (actualResidueRank_cokernel_support R M w p).mpr hSurj
  apply Filter.mem_of_superset (hU.mem_nhds hpU)
  intro q hq
  let L := q.asIdeal.ResidueField
  let : Nontrivial R := (algebraMap R L).domain_nontrivial
  have hF : Function.Surjective (f.baseChange L) :=
    (actualResidueRank_cokernel_support R M w q).mp hq
  have hDim := LinearMap.finrank_le_finrank_of_surjective hF
  let b : Module.Basis (Fin m) R (Fin m →₀ R) := Finsupp.basisSingleOne
  have hRank : Module.finrank L (L ⊗[R] (Fin m →₀ R)) = m := by
    rw [Module.finrank_eq_card_basis (b.baseChange L), Fintype.card_fin]
  change actualFiniteModuleResidueRank R M q ≤ Module.finrank L (L ⊗[R] (Fin m →₀ R)) at hDim
  have hDim' : actualFiniteModuleResidueRank R M q ≤ m := hRank ▸ hDim
  exact hDim'.trans hp

/-- Each actual residue rank level of a finite module over a noetherian
ring is constructible. -/
theorem isConstructible_actualFiniteModuleResidueRank_eq [IsNoetherianRing R] (n : ℕ) :
    IsConstructible {p : PrimeSpectrum R | actualFiniteModuleResidueRank R M p = n} := by
  have hOpen : ∀ m : ℕ, IsConstructible
      {p : PrimeSpectrum R | actualFiniteModuleResidueRank R M p ≤ m} := fun m ↦
    (NoetherianSpace.isCompact _).isConstructible (isOpen_actualFiniteModuleResidueRank_le R M m)
  cases n with
  | zero => simpa using hOpen 0
  | succ n =>
    convert (hOpen (n + 1)).sdiff (hOpen n) using 1
    ext p
    change actualFiniteModuleResidueRank R M p = n + 1 ↔
      actualFiniteModuleResidueRank R M p ≤ n + 1 ∧ ¬ actualFiniteModuleResidueRank R M p ≤ n
    omega

end WP.AlgebraicGeometry.MarkedCurves
