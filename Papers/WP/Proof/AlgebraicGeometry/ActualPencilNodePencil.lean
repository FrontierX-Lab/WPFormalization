import Papers.WP.Proof.AlgebraicGeometry.ActualPencilHomogeneousJet

/-! A covering pencil on a high power with a local parameter at every singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

theorem span_pair_unit {T : Type} [CommRing T] {x y w : T} (hy : IsUnit y) :
    Ideal.span {x*y,w} = Ideal.span {x,w} := by
  rw [Ideal.span_insert, Ideal.span_singleton_mul_right_unit hy, ← Ideal.span_insert]

def Params {n : ℕ} (s : L n) : Prop :=
  ∀ (j : Nodes p) (i : ι) (hi : j.val ∈ O i), ∃ w : X.presheaf.stalk j.val,
    maximalIdeal (X.presheaf.stalk j.val) =
      Ideal.span {X.presheaf.germ (⊤ ⊓ O i) j.val ⟨trivial,hi⟩ (s.val i),w}

theorem factors [IsAlgClosed K] [LocallyOfFiniteType p] (hn : AtWorstNodal p)
    (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) (ht : IsAffineOpen (D t))
    (hJ : ∀ j : Nodes p, j.val ∈ D t) (j : Nodes p) :
    ∃ c : K, ∀ (i : ι) (hi : j.val ∈ O i), evalAt p O u j.val i hi
      (e 1 s - algebraMap K A c * e 1 t) ∈ maximalIdeal (X.presheaf.stalk j.val) := by
  let V := D t
  let _ : Algebra K Γ(X, V) := actualOpenGroundAlgebra p V
  obtain ⟨ε,hε⟩ := exists_actualAffineClosedPointEvaluation p V ht ⟨j.val,hJ j⟩
    (nodes_closed p hn j)
  let c := ε (R t s)
  have hk : R t s - affineGroundConstants p V c ∈ (ht.primeIdealOf ⟨j.val,hJ j⟩).asIdeal := by
    change _ ∈ (ht.isoSpec.hom ⟨j.val,hJ j⟩).asIdeal
    rw [← hε]
    change ε (R t s - algebraMap K Γ(X, V) c) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  rw [ht.primeIdealOf_eq_map_closedPoint] at hk
  change X.presheaf.germ V j.val (hJ j) (R t s - affineGroundConstants p V c) ∈
    maximalIdeal (X.presheaf.stalk j.val) at hk
  rw [map_sub] at hk
  refine ⟨c, fun i hi => ?_⟩
  rw [map_sub, map_mul, evalAt_scalar p O u _ i hi hu t (hJ j),
    ← evalAt_ratio p O u _ i hi hu t s (hJ j), ← sub_mul]
  exact Ideal.mul_mem_right _ _ hk

set_option maxHeartbeats 1850000 in
-- Keep the affine jet and the homogeneous numerator over the same original curve.
theorem parametrized_pencil [IsAlgClosed K] [NoetherianSpace X] [X.IsSeparated] [Finite ι]
    [IsLocallyNoetherian X] [LocallyOfFiniteType p] (hn : AtWorstNodal p)
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j))
    (s t : L 1) (ht : IsAffineOpen (D t)) (hc : D s ⊔ D t = ⊤)
    (hJ : ∀ j : Nodes p, j.val ∈ D t) :
    ∃ (d : ℕ) (_ : 0 < d) (z w : L d), D z ⊔ D w = ⊤ ∧ Params p O u z := by
  let _ : Finite (Nodes p) := nodes_finite p hn
  obtain ⟨b, hb⟩ := node_jet p hn (D t) ht hJ
  obtain ⟨m, r, hr⟩ := read_exhaustive p O u hO hu t b
  choose c hF using factors p O u hn hu s t ht hJ
  have hs₁ : e 1 s ∈ G 1 := ⟨s,rfl⟩
  have ht₁ : e 1 t ∈ G 1 := ⟨t,rfl⟩
  obtain ⟨k,hk,a,ha,hb'⟩ := raised_degree G hs₁ ht₁ c r
  have hd : 0 < m+k := by omega
  have hz := a.property
  have hw := graded_power G ht₁ (m+k)
  rw [actualAffineSectionRing_grade_eq_range] at hw
  change a.val ∈ LinearMap.range (e (m+k)) at hz
  obtain ⟨z,hz⟩ := hz
  obtain ⟨w,hw⟩ := hw
  refine ⟨m+k, hd,z,w,top_unique ?_, ?_⟩
  · intro x _
    have H : x ∈ D s ⊔ D t := hc.symm ▸ Opens.mem_top _
    by_cases h : x ∈ D t
    · obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
      have hi' : x ∈ O i := (frameOpen O u t i hi).2
      right
      change x ∈ D w
      rw [← evalAt_unit_iff p O u x i hi' hu, hw, map_pow]
      exact ((evalAt_unit_iff p O u x i hi' hu t).mpr h).pow _
    · have h' := H.resolve_right h
      obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h'
      have hi' : x ∈ O i := (frameOpen O u s i hi).2
      left
      change x ∈ D z
      rw [← evalAt_unit_iff p O u x i hi' hu, hz]
      exact ha _ ((evalAt_unit_iff p O u x i hi' hu s).mpr h')
        (fun he => h ((evalAt_unit_iff p O u x i hi' hu t).mp he))
  · intro j i hi
    let φ := evalAt p O u j.val i hi
    have ht' : IsUnit (φ (e 1 t)) := (evalAt_unit_iff p O u j.val i hi hu t).mpr (hJ j)
    have hr' := evalAt_read p O u j.val i hi hu t (hJ j) m r
    rw [hr] at hr'
    obtain ⟨v, hv⟩ := hb j
    have h : maximalIdeal (X.presheaf.stalk j.val) = Ideal.span {φ r.val * φ (e 1 t) ^ k, v} := by
      rw [span_pair_unit (ht'.pow _), ← hr', span_pair_unit (ht'.pow _)]
      exact hv
    refine ⟨v, ?_⟩
    rw [← evalAt_section p O u j.val i hi, hz]
    exact actualLocalParameters_replaceModuloSquare _ _ _ h (hb' φ j (hF j i hi))

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
