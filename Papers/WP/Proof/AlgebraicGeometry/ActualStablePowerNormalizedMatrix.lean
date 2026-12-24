import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerMatrixReconstruction

/-! Unique projective coordinates of the marked transport on each scalar test. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves

section Projector

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {r s : ℕ}

private theorem combination_eq_iff (u : Fin s → A) (J : Matrix (Fin s) (Fin s) R)
    (hker : ∀ t : Fin s → R, (∑ i, t i • u i) = 0 ↔ J.mulVec t = 0)
    (x y : Fin s → R) :
    (∑ i, algebraMap R A (x i) * u i) = (∑ i, algebraMap R A (y i) * u i) ↔
      J.mulVec x = J.mulVec y := by
  have h := hker (x - y)
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.mulVec_sub,
    sub_eq_zero] at h
  simp only [Algebra.smul_def] at h
  exact h

private theorem normalizedColumn (u : Fin s → A) (J : Matrix (Fin s) (Fin s) R)
    (hJ : J * J = J) (hker : ∀ t : Fin s → R, (∑ i, t i • u i) = 0 ↔ J.mulVec t = 0)
    (z : A) (hz : z ∈ Submodule.span R (Set.range u)) :
    ∃! c : Fin s → R, z = ∑ i, algebraMap R A (c i) * u i ∧ J.mulVec c = c := by
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := u)).mp hz
  have he : J.mulVec (J.mulVec t) = J.mulVec t := by rw [Matrix.mulVec_mulVec, hJ]
  simp only [Algebra.smul_def] at ht
  refine ⟨J.mulVec t, ⟨ht.symm.trans ((combination_eq_iff u J hker _ _).mpr he.symm), he⟩, ?_⟩
  intro c hc
  exact hc.2.symm.trans ((combination_eq_iff u J hker _ _).mp (hc.1.symm.trans ht.symm))

private theorem normalizedMatrix (u : Fin s → A) (J : Matrix (Fin s) (Fin s) R)
    (hJ : J * J = J) (hker : ∀ t : Fin s → R, (∑ i, t i • u i) = 0 ↔ J.mulVec t = 0)
    (z : Fin r → A) (hz : ∀ i, z i ∈ Submodule.span R (Set.range u)) :
    ∃! M : Matrix (Fin s) (Fin r) R,
      (∀ i, z i = ∑ j, algebraMap R A (M j i) * u j) ∧
      ∀ i, J.mulVec (fun j => M j i) = fun j => M j i := by
  choose c hc hu using fun i => ExistsUnique.exists (normalizedColumn u J hJ hker (z i) (hz i))
  refine ⟨Matrix.of (fun j i => c i j), ⟨hc, hu⟩, ?_⟩
  intro M hM
  ext j i
  have he := (normalizedColumn u J hJ hker (z i) (hz i)).unique
    (show z i = ∑ j, algebraMap R A (M j i) * u j ∧
      J.mulVec (fun j => M j i) = fun j => M j i from ⟨hM.1 i, hM.2 i⟩) ⟨hc i, hu i⟩
  exact congrFun he j

end Projector

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {g n d r s : ℕ}
    (F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "piece" => actualStablePowerPiece
local notation "t" => Spec.algebraMap R T
local notation "FT" => cartesianStableFamily F t
local notation "HT" => cartesianStableFamily H t
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

private theorem markedMem (a : F ≅ H) (x : ringOf F) (hx : x ∈ piece F d) :
    forward a x ∈ piece H d := by
  rw [← marked_map]
  exact (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
    a.inv (C F) (C H) d x).mpr hx

omit [Algebra R T] in
@[elab_without_expected_type]
private theorem normalizedOnFamilies
    (A B : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (p : ringOf F →+* ringOf A) (q : ringOf H →+* ringOf B)
    (a : A ≅ B) (u : Fin r → ringOf F) (v : Fin s → ringOf H)
    (J : Matrix (Fin s) (Fin s) T) (hJ : J * J = J)
    (hu : Submodule.span T (Set.range fun i => p (u i)) = piece A d)
    (hv : Submodule.span T (Set.range fun j => q (v j)) = piece B d)
    (hker : ∀ c : Fin s → T, (∑ j, c j • q (v j)) = 0 ↔ J.mulVec c = 0) :
    ∃! M : Matrix (Fin s) (Fin r) T,
      (∀ i, forward a (p (u i)) = ∑ j, algebraMap T (ringOf B) (M j i) * q (v j)) ∧
      ∀ i, J.mulVec (fun j => M j i) = fun j => M j i := by
  refine normalizedMatrix (A := ringOf B) (fun j => q (v j)) J hJ hker
    (fun i => forward a (p (u i))) ?_
  intro i
  rw [hv]
  apply markedMem _ _ a
  rw [← hu]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- The normalized matrix is unique even if the chosen columns are redundant. -/
theorem existsUnique_actualStablePowerNormalizedMatrix
    (u : ActualStablePowerColumns F d) (v : ActualStablePowerColumns H d) (a : FT ≅ HT) :
    ∃! M : Matrix (Fin v.count) (Fin u.count) T,
      actualMarkedMatrixRecords F H u.sections v.sections a M ∧
      ∀ i, (v.projector.map (algebraMap R T)).mulVec (fun j => M j i) = fun j => M j i := by
  have hJ : v.projector.map (algebraMap R T) * v.projector.map (algebraMap R T) =
      v.projector.map (algebraMap R T) := by
    rw [← Matrix.map_mul, v.valid.1]
  exact normalizedOnFamilies F H FT HT (pull F t) (pull H t) a u.sections v.sections
    _ hJ (u.valid.2.2.2 T).1 (v.valid.2.2.2 T).1 (v.valid.2.2.2 T).2

variable {D : Type} [CommRing D] [Algebra R D]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
omit [Algebra R D] [Algebra R T] in
@[elab_without_expected_type]
private theorem carryColumns
    (A B : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (P Q : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (k : D →+* T)
    (i : P ≅ cartesianStableFamily A (Spec.map (CommRingCat.ofHom k)))
    (j : Q ≅ cartesianStableFamily B (Spec.map (CommRingCat.ofHom k)))
    (a : A ≅ B) (b : P ≅ Q)
    (hc : b ≪≫ j = i ≪≫ (cartesianStableFamilyFunctor (Spec.map (CommRingCat.ofHom k))).mapIso a)
    (p : ringOf F →+* ringOf A) (q : ringOf H →+* ringOf B)
    (p' : ringOf F →+* ringOf P) (q' : ringOf H →+* ringOf Q)
    (hp : (pull A (Spec.map (CommRingCat.ofHom k))).comp p = (forward i).comp p')
    (hq : (pull B (Spec.map (CommRingCat.ofHom k))).comp q = (forward j).comp q')
    (u : Fin r → ringOf F) (v : Fin s → ringOf H)
    (M : Matrix (Fin s) (Fin r) D) (N : Matrix (Fin s) (Fin r) T)
    (hn : ∀ r s, k (M r s) = N r s)
    (h : ∀ x, forward a (p (u x)) = ∑ y, algebraMap D (ringOf B) (M y x) * q (v y)) :
    ∀ x, forward b (p' (u x)) = ∑ y, algebraMap T (ringOf Q) (N y x) * q' (v y) := by
  let c : cartesianStableFamily A (Spec.map (CommRingCat.ofHom k)) ≅
      cartesianStableFamily B (Spec.map (CommRingCat.ofHom k)) :=
    (cartesianStableFamilyFunctor (Spec.map (CommRingCat.ofHom k))).mapIso a
  have hc' : b ≪≫ j = i ≪≫ c := hc
  have hf : (pull B (Spec.map (CommRingCat.ofHom k))).comp (forward a) =
      (forward c).comp (pull A (Spec.map (CommRingCat.ofHom k))) :=
    pull_forward A (Spec.map (CommRingCat.ofHom k)) a
  intro x
  apply forward_injective j
  have hpu := RingHom.congr_fun hp (u x)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hpu
  rw [← RingHom.comp_apply, forward_comp, hc', ← forward_comp i c,
    RingHom.comp_apply,
    ← hpu, ← RingHom.comp_apply, ← hf, RingHom.comp_apply, h x, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro y _
  have hqv := RingHom.congr_fun hq (v y)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hqv
  rw [map_mul, map_mul, pull_algebraMap B k, hn, forward_commutes, hqv]

local notation "l" => Spec.algebraMap R D

variable (φ : D →ₐ[R] T)

local notation "bb" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "ef" => cartesianStableFamilyDirectToIterated F l bb t (actualSpecMap_algHom_over φ)
local notation "eh" => cartesianStableFamilyDirectToIterated H l bb t (actualSpecMap_algHom_over φ)
local notation "FD" => cartesianStableFamily F l
local notation "HD" => cartesianStableFamily H l

private theorem originalSquare :
    (pull FD bb).comp (pull F l) = (forward ef).comp (pull F t) := by
  let : Algebra D T := φ.toRingHom.toAlgebra
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  exact pull_comp (S := D) (T := T) F (actualSpecMap_algHom_over φ)

/-- The marked matrix record itself commutes with every scalar change of the two paths. -/
theorem actualMarkedMatrixRecords_map
    (u : Fin r → ringOf F) (v : Fin s → ringOf H) (a : FD ≅ HD) (b : FT ≅ HT)
    (hc : b ≪≫ eh = ef ≪≫ (cartesianStableFamilyFunctor bb).mapIso a)
    (M : Matrix (Fin s) (Fin r) D) (h : actualMarkedMatrixRecords F H u v a M) :
    actualMarkedMatrixRecords F H u v b (M.map φ) := by
  exact carryColumns F H FD HD FT HT φ.toRingHom ef eh a b hc
    (pull F l) (pull H l) (pull F t) (pull H t)
    (originalSquare F φ) (originalSquare H φ) u v M (M.map φ) (fun _ _ => rfl) h

variable (u : ActualStablePowerColumns F d) (v : ActualStablePowerColumns H d)

/-- Canonical coordinates of the marked comparison, projected to the idempotent image. -/
def actualStablePowerNormalizedMatrix (a : FT ≅ HT) : Matrix (Fin v.count) (Fin u.count) T :=
  (existsUnique_actualStablePowerNormalizedMatrix F H u v a).choose

/-- The canonical coordinates record the actual marked operator on all generators. -/
theorem actualStablePowerNormalizedMatrix_records (a : FT ≅ HT) :
    actualMarkedMatrixRecords F H u.sections v.sections a
      (actualStablePowerNormalizedMatrix F H u v a) :=
  (existsUnique_actualStablePowerNormalizedMatrix F H u v a).choose_spec.1.1

omit [Algebra R D] [Algebra R T] in
private theorem projectorMap {A B : Type} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (J : Matrix (Fin s) (Fin s) R) (x : Fin s → A)
    (hx : (J.map (algebraMap R A)).mulVec x = x) :
    (J.map (algebraMap R B)).mulVec (fun i => f (x i)) = fun i => f (x i) := by
  funext i
  simpa only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, map_sum, map_mul, f.commutes]
    using congrArg f (congrFun hx i)

/-- The normalized coordinates specialize entrywise, without a choice of bases. -/
theorem actualStablePowerNormalizedMatrix_map (a : FD ≅ HD) (b : FT ≅ HT)
    (hc : b ≪≫ eh = ef ≪≫ (cartesianStableFamilyFunctor bb).mapIso a) :
    actualStablePowerNormalizedMatrix F H u v b =
      (actualStablePowerNormalizedMatrix F H u v a).map φ := by
  apply (existsUnique_actualStablePowerNormalizedMatrix F H u v b).unique
  · exact (existsUnique_actualStablePowerNormalizedMatrix F H u v b).choose_spec.1
  · refine ⟨actualMarkedMatrixRecords_map F H φ _ _ a b hc _
      (actualStablePowerNormalizedMatrix_records F H u v a), ?_⟩
    intro i
    exact projectorMap φ v.projector (fun j => actualStablePowerNormalizedMatrix F H u v a j i)
      ((existsUnique_actualStablePowerNormalizedMatrix F H u v a).choose_spec.1.2 i)

end WP.AlgebraicGeometry.MarkedCurves
