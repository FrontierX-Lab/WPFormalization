import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedDensity

/-! Every evaluation in a good cut gives a genuine point of the curve.
The argument only uses exactness and the original projective comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction


open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "G" => actualZariskiLineSectionRing_grade (opens F) (units F)
local notation "E" => actualAffineSectionRing_gradeInclusion q (opens F) (units F)
variable {l r : ℕ}

variable {F} {C : Cut F d k}

theorem relevant (h : Good C) (i : Fin k) :
    ∃ z : actualZariskiLineSectionRing O U, z ∈ G (d + 2) ∧ C.eval i z ≠ 0 := by
  obtain ⟨z,hz,he⟩ := (h.exact 2 le_rfl (by decide)).onto 1
  refine ⟨z, ?_, ?_⟩
  · change z ∈ actualAffineSectionRing_grade q O U (d + 2) at hz
    rw [actualAffineSectionRing_grade_eq_range] at hz
    obtain ⟨a,rfl⟩ := hz
    exact (actualZariskiLineSectionRing_gradeEquiv O U (d + 2) a).property
  · have hi : C.eval i z = 1 := congrFun he i
    exact hi ▸ one_ne_zero

theorem projective_evaluation (h : Good C) (i : Fin k) :
    ∃ y : Proj G, ∀ (e : ℕ) (s : Sections F e),
      y ∈ Proj.basicOpen G (E e s) ↔ C.eval i (E e s) ≠ 0 := by
  let I : Ideal (actualZariskiLineSectionRing O U) := RingHom.ker (C.eval i).toRingHom
  let J := Ideal.homogeneousCore G I
  have hp : I.IsPrime := RingHom.ker_isPrime (C.eval i).toRingHom
  have hl : J.toIdeal ≤ I := Ideal.toIdeal_homogeneousCore_le _ _
  have hn : ¬ HomogeneousIdeal.irrelevant G ≤ J := by
    obtain ⟨z,hz,he⟩ := relevant h i
    intro hJ
    exact he (hl (hJ (HomogeneousIdeal.mem_irrelevant_of_mem G (i := d + 2) (by omega) hz)))
  refine ⟨⟨J,hp.homogeneousCore,hn⟩,?_⟩
  intro e s
  change E e s ∉ J ↔ E e s ∉ I
  apply not_iff_not.mpr
  exact ⟨fun hz => hl hz, fun hz => Ideal.mem_homogeneousCore_of_homogeneous_of_mem (𝒜 := G)
    ⟨e,(actualZariskiLineSectionRing_gradeEquiv O U e s).property⟩ hz⟩

variable [IsAlgClosed K] [CharZero K]

theorem actual_evaluation (hr : 2 < 2 * g + n) (h : Good C) (i : Fin k) :
    ∃ x : X, ∀ (e : ℕ) (_ : 0 < e) (s : Sections F e), x ∈ nv s ↔ C.eval i (E e s) ≠ 0 := by
  let _ : IsProper q := F.prestable.proper
  let _ : (X).IsSeparated := ⟨by rw [← terminal.comp_from (q)]; infer_instance⟩
  have hW : actualZariskiLineSectionProj_generatedOpen O U = ⊤ := by
    apply (actualZariskiLineSectionProj_generatedOpen_eq_top_iff O U).mpr
    intro x
    obtain ⟨s,hs⟩ := power_generated F hr (e := 2) le_rfl x
    exact ⟨2,by decide,s,Opens.mem_iSup.mp hs⟩
  have ha (i j : Fin (A).size) : IsAffineOpen ((⊤ : (X).Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact ((A).opens i).property.inf ((A).opens j).property
  have hs := (actualAffineSectionProj_generatedMap_proper_surjective O U
    (frame_affine F) ha (unit F) q hW).2.1
  obtain ⟨y,hy⟩ := projective_evaluation h i
  let e := actualAffineSectionRing_groundProjIso q O U
  let f := actualZariskiLineSectionProj_generatedMap O U (unit F)
  obtain ⟨x,hx⟩ := hs.surj (e.inv y)
  have he : f x = y := e.inv.isOpenEmbedding.injective hx
  refine ⟨x.val,?_⟩
  intro d hd s
  rw [← hy d s, ← he]
  have hw := actualZariskiLineSectionProj_generatedMap_preimage O U s hd (unit F)
  exact (Iff.of_eq (congrArg (fun D => x ∈ D) hw)).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
