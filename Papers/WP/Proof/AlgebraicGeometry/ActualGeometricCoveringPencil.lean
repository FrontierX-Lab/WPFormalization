import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePowerPencilNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAffineSubopen

/-! A genuine degree-one covering pencil in a positive power on a proper nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

private theorem properCurve_not_isAffine {K : Type} [Field K] {Y : Scheme.{0}}
    (r : Y ⟶ Spec (CommRingCat.of K)) [IsProper r] (hd : topologicalKrullDim Y = 1) :
    ¬ IsAffine Y := by
  intro h
  let _ := h
  let _ : IsFinite r := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hFin := r.finite_preimage_singleton (IsLocalRing.closedPoint K)
  have hAll : r ⁻¹' ({IsLocalRing.closedPoint K} : Set (Spec (CommRingCat.of K))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact Subsingleton.elim _ _
  rw [hAll, Set.finite_univ_iff] at hFin
  let _ : Finite ↥Y := hFin
  let _ : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace r
  let _ : DiscreteTopology ↥Y := inferInstance
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
  rw [hd] at h₀
  exact (show ¬ (1 : WithBot ℕ∞) ≤ 0 by decide) h₀

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

def powerTransition (d : ℕ) (i j : ι) : Γ(X, O i ⊓ O j) := u i j ^ d

local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

private def locus (s : Γ(actualZariskiGluedLine O u, ⊤)) : X.Opens :=
  ⨆ i, X.basicOpen (s.val i)

theorem regrade (d : ℕ) (s : L d) :
    ∃ z : actualZariskiLinePowerSections O (powerTransition O u d) 1,
      actualZariskiLinePowerSections_nonvanishing O (powerTransition O u d) z = D s := by
  change ∃ z, locus O (fun i j => (u i j ^ d) ^ 1) z = locus O (fun i j => u i j ^ d) s
  rw [show (fun i j => (u i j ^ d) ^ 1) = (fun i j => u i j ^ d) from
    funext fun _ => funext fun _ => pow_one _]
  exact ⟨s, rfl⟩

theorem affine_ne_top [IsProper p] (hd : topologicalKrullDim X = 1)
    {V : X.Opens} (hV : IsAffineOpen V) : V ≠ ⊤ := by
  intro h
  subst V
  let _ : IsAffine (⊤ : X.Opens).toScheme := hV
  exact properCurve_not_isAffine p hd (IsAffine.of_isIso X.topIso.inv)

theorem exists_positive_pencil [Infinite K] [IsProper p] [NoetherianSpace X] [Finite ι]
    (hn : AtWorstNodal p)
    (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hJ : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : L d), IsAffineOpen (D s) ∧ x ∈ D s) :
    ∃ (d : ℕ) (_ : 0 < d) (s t : L d), IsAffineOpen (D s) ∧ IsAffineOpen (D t) ∧
      D s ⊔ D t = ⊤ := by
  have hc : actualZariskiLineSectionProj_hasPositiveCover O u := by
    intro x
    obtain ⟨d, hd, s, _, hx⟩ := cover x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩
  let j := actualZariskiLineSectionProj_comparison O u hu hc
  obtain ⟨d, hd, _, ⟨s, rfl⟩, _, ⟨t, rfl⟩, hp⟩ :=
    exists_actualNodalFibreTwoPositiveOpens (affineGroundConstantsTop p).hom
      (actualZariskiLineSectionRing_grade O u) p hn j
  have ha := actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
    O u hO hJ hu p cover (d := d)
  refine ⟨d, hd, s, t, ha s hd, ha t hd, top_unique ?_⟩
  intro x _
  rw [← actualZariskiLineSectionProj_comparison_preimage O u s hd hu hc,
    ← actualZariskiLineSectionProj_comparison_preimage O u t hd hu hc]
  exact hp x

/-- Take a covering pencil of some degree, square it to ensure degree at least two,
and regrade by that power. The affine opens remain unchanged. -/
theorem exists_geometric_pencil [Infinite K] [IsProper p] [NoetherianSpace X] [Finite ι]
    (hn : AtWorstNodal p)
    (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hJ : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : L d), IsAffineOpen (D s) ∧ x ∈ D s) :
    ∃ (d : ℕ) (_ : 2 ≤ d),
      let v := powerTransition O u d
      ∃ s t : actualZariskiLinePowerSections O v 1,
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O v s) ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O v t) ∧
        actualZariskiLinePowerSections_nonvanishing O v s ⊔
          actualZariskiLinePowerSections_nonvanishing O v t = ⊤ := by
  obtain ⟨d, hd, s, t, hs, ht, hc⟩ := exists_positive_pencil p O u hn hO hJ hu cover
  have square (x : L d) :
      ∃ z : actualZariskiLinePowerSections O (powerTransition O u (d + d)) 1,
        actualZariskiLinePowerSections_nonvanishing O (powerTransition O u (d + d)) z = D x := by
    obtain ⟨z, hz⟩ := regrade O u (d + d) (actualZariskiLinePowerSections_mul O u x x)
    refine ⟨z, hz.trans ?_⟩
    change (⨆ i, X.basicOpen (x.val i * x.val i)) = ⨆ i, X.basicOpen (x.val i)
    simp only [X.basicOpen_mul, inf_idem]
  obtain ⟨a, ha⟩ := square s
  obtain ⟨b, hb⟩ := square t
  refine ⟨d + d, by omega, a, b, ?_⟩
  rw [ha, hb]
  exact ⟨hs, ht, hc⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
