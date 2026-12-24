import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInteriorRailAvoidance
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCuffReferenceAnnulus
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutExteriorPaths

/-! A genuine interior contour can be cleared from an actual regular
Fermi parallel and bounds a compact annulus to the cleared rail. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Topology.SimpleLoopPrimitive
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- The original regular crossing-removal motion preserves the written
lift parameter and fixes the protected curves. Its terminal contour
and the literal interior rail bound an annulus inside the same cut. -/
theorem exists_actual_interior_reference_annulus_after_rail_avoidance {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ ≤ l.group)
    (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (hInterior : ∀ x, π (q x) ∈ interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hEssential : ∀ i, basedClass (placed i) ≠ 1)
    (hProtect : ∀ i, Disjoint (placed i).trace (range (π ∘ q))) :
    let frame := conjugator γ hγ
    let Rail (r : ℝ) := range (fun s : ℝ => π (frame • fermiPoint r s))
    Rail 0 ⊆ interior (imageDomain Γ C) →
    (∀ i, Disjoint (placed i).trace (Rail 0)) →
    ∃ (r : ℝ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ)
      (f g : ClosedLoop (OrbitSurface Γ)),
      |r| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)) ∧
      (∀ t, M.coverLift (1, q t) = p t) ∧ (∀ t, p (t + 1) = γ • p t) ∧
      ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧ (∀ t, deriv (fun s => (p s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ f.Simple ∧ g.Simple ∧
      (∀ t : unitInterval, f.map t = π (p t.val)) ∧
      (∀ t : unitInterval, g.map t = π (frame • fermiPoint r (translationLength γ * t.val))) ∧
      (∀ i (t : unitInterval) x, π x ∈ (placed i).trace → M.coverLift (t, x) = x) ∧
      (∀ i, Disjoint (placed i).trace (Rail r)) ∧
      ∃ B : AnnulusBetween f g, range B.map ⊆ interior (imageDomain Γ C) := by
  let frame := conjugator γ hγ
  let ell := translationLength (γ : SL(2, ℝ))
  let width := Real.arsinh (1 / Real.sinh (ell / 2))
  dsimp only
  intro hCenter hCenterProtect
  obtain ⟨r, M, p, hr, hRail, hRailFix, hp, hpDeck, hFix, hDis, hpSmooth, hpReg, hpSimple, hpInside⟩ :=
    exists_actual_cut_motion_avoiding_an_interior_fermi_rail Δ F z hz P l hΔ q γ hDeck hγ
      hq hReg hSimple hInterior placed hEssential hProtect hCenter hCenterProtect
  let rail (t : ℝ) := frame • fermiPoint r (ell * t)
  have hRailCont : Continuous rail := (continuous_const_smul frame).comp
    (fermiChart.symm.continuous.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
  have hRailDeck (t : ℝ) : rail (t + 1) = γ • rail t := by
    change frame • fermiPoint r (ell * (t + 1)) = (γ : SL(2, ℝ)) • (frame • fermiPoint r (ell * t))
    dsimp only [frame, ell]
    rw [Axial.Deformation.action_via_conjugator, ← translationLength_eq_traceLength γ hγ,
      diagonal_smul, ← fermiPoint_shift, mul_add, mul_one]
  have hpCont : Continuous p := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hpSmooth.continuous
  let f := closedLoop_of_periodic_lift p hpCont γ hpDeck
  let g := closedLoop_of_periodic_lift rail hRailCont γ hRailDeck
  let Q : C(unitInterval, ℍ) := ⟨fun t => p t.val, hpCont.comp continuous_subtype_val⟩
  let R : C(unitInterval, ℍ) := ⟨fun t => rail t.val, hRailCont.comp continuous_subtype_val⟩
  have hQEnd : Q 1 = (γ : SL(2, ℝ)) • Q 0 := by
    change p 1 = γ • p 0
    simpa only [zero_add] using hpDeck 0
  have hREnd : R 1 = (γ : SL(2, ℝ)) • R 0 := by
    change rail 1 = γ • rail 0
    simpa only [zero_add] using hRailDeck 0
  have hf : f.Simple := closedLoop_of_periodic_lift_simple p hpCont γ hpDeck hpSimple
  obtain ⟨paths, hParam, _, _, _, hInj, _, _⟩ := exists_parallel_family_in_fermi_tube Γ f hf
    Q (fun _ => rfl) γ hQEnd hγ width 1 zero_lt_one le_rfl le_rfl
    (fun _ : Unit => r) (fun _ => 0) (fun _ => 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => hr) (fun _ => Or.inl rfl)
  have hRailSimple : InjOn (π ∘ rail) (Ico (0 : ℝ) 1) := by
    have he : (fun s => π (paths () (0, s))) = π ∘ rail := by
      funext s
      rw [hParam]
      simp only [sub_self, zero_mul, sub_zero, one_mul, zero_add, Function.comp_apply, rail, frame, ell]
    exact he ▸ hInj () 0
  have hg : g.Simple := closedLoop_of_periodic_lift_simple rail hRailCont γ hRailDeck hRailSimple
  have hγNe : γ ≠ 1 := by
    intro he
    rw [he] at hγ
    norm_num [Matrix.trace_fin_two] at hγ
  have hNonNull := WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
    Γ f Q rfl γ hQEnd hγNe
  have hHom := original_freelyHomotopic_of_aligned_deck Γ f g Q R rfl rfl γ hQEnd hREnd
  have hfTrace : f.trace ⊆ range (π ∘ p) := by rintro _ ⟨t, rfl⟩; exact mem_range_self t.val
  have hgTrace : g.trace ⊆ range (fun s : ℝ => π (frame • fermiPoint r s)) := by
    rintro _ ⟨t, rfl⟩
    exact mem_range_self (ell * t.val)
  have hfInside : f.trace ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨t, rfl⟩
    exact hpInside t.val
  have hAnnulus := exists_annulus_between_disjoint_contours_in_cut_interior Δ F z hz f g hf hg
    hfInside (hgTrace.trans hRail) hNonNull (Or.inl hHom) (hDis.mono hfTrace hgTrace)
  exact ⟨r, M, p, f, g, hr, hp, hpDeck, hpSmooth, hpReg, hpSimple, hf, hg,
    fun _ => rfl, fun _ => rfl, hFix, hRailFix, hAnnulus⟩

end WP.Spectral.RelativeGeodesic
