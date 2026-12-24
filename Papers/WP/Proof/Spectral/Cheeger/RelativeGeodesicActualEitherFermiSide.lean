import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualDisjointFermiPlacement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The physical contour chooses one of the two sides of the original
disjoint Fermi rail, and both choices preserve its old written lift. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Place a disjoint original contour exactly on its interior Fermi
parallel, selecting its actual physical side and preserving every
companion in a different class or on a separated parallel of the same class. -/
theorem exists_actual_original_fermi_parallel_placement_with_separated_companions {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (hTube : |R| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0) :
    let P := conjugator γ hγ
    let Rail := range (fun s : ℝ => π (P • fermiPoint R s))
    Rail ⊆ interior (imageDomain Γ C) →
    Disjoint (range (π ∘ q)) Rail →
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ i, Disjoint (fixed i).trace Rail) →
    (∀ i, (∀ c : Γ, ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) ∨
      ∃ r : ℝ, (δ i = γ ∨ δ i = γ⁻¹) ∧
        (∀ t : unitInterval, (originalFermiSecantChart P (Lδ i t)).im = r) ∧
        ((r < R ∧ ∀ t, r < (originalFermiSecantChart P (q t)).im) ∨
          (R < r ∧ ∀ t, (originalFermiSecantChart P (q t)).im < r))) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  let u (t : ℝ) := (d (q t)).im
  let Rail := range (fun s : ℝ => π (P • fermiPoint R s))
  dsimp only
  intro hRail hDis hFixedq hFixedRail hSeparated
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hNo (t : ℝ) : u t ≠ R := by
    intro he
    have hqR : P • fermiPoint R (d (q t)).re = q t := by
      apply d.injective
      rw [originalFermiSecantChart_point]
      exact Complex.ext rfl he.symm
    exact disjoint_left.mp hDis (mem_range_self t) ⟨(d (q t)).re,congrArg π hqR⟩
  have hu : Continuous u := Complex.continuous_im.comp (d.continuous.comp hCont)
  have hCover : range u ⊆ Iio R ∪ Ioi R := by
    rintro _ ⟨t,rfl⟩
    exact lt_or_gt_of_ne (hNo t)
  have hApart : Disjoint (Iio R) (Ioi R) :=
    disjoint_left.mpr fun x (h₁ : x < R) (h₂ : R < x) => lt_irrefl x (h₁.trans h₂)
  rcases (isPreconnected_range hu).subset_or_subset isOpen_Iio isOpen_Ioi hApart hCover with hInner | hOuter
  · have hγ' : 2 < |Matrix.trace ((γ⁻¹ : Γ) : SL(2, ℝ)).val| := by
      rwa [Subgroup.coe_inv,trace_inv]
    have hTube' : |-R| < Real.arsinh (1 / Real.sinh (translationLength ((γ⁻¹ : Γ) : SL(2, ℝ)) / 2)) := by
      rwa [abs_neg,Subgroup.coe_inv,translationLength_inv]
    let q' (t : ℝ) := q (-t)
    have hq' : ContDiff ℝ ∞ (fun t => (q' t : ℂ)) := hq.comp contDiff_neg
    have hReg' (t : ℝ) : deriv (fun x => (q' x : ℂ)) t ≠ 0 := by
      change deriv (fun x => (q (-x) : ℂ)) t ≠ 0
      rw [deriv_comp_neg (f := fun x : ℝ => (q x : ℂ)),neg_ne_zero]
      exact hReg (-t)
    have hDeck' (t : ℝ) : q' (t+1) = γ⁻¹ • q' t := by
      have he := hDeck (-(t+1))
      rw [show -(t+1)+1 = -t by ring] at he
      change q (-(t+1)) = γ⁻¹ • q (-t)
      rw [he,inv_smul_smul]
    let f := closedLoop_of_periodic_lift q hCont γ hDeck
    have hf : f.Simple := closedLoop_of_periodic_lift_simple q hCont γ hDeck hSimple
    have hSimple' : InjOn (π ∘ q') (Ico (0 : ℝ) 1) := by
      intro a ha b hb he
      have hShort : max (-a) (-b) < min (-a) (-b) + 1 := by
        rcases le_total a b with hab | hba
        · rw [max_eq_left (neg_le_neg hab),min_eq_right (neg_le_neg hab)]
          linarith only [ha.1,hb.2]
        · rw [max_eq_right (neg_le_neg hba),min_eq_left (neg_le_neg hba)]
          linarith only [hb.1,ha.2]
      have hInj := (original_short_arc_projection_and_deck_disjointness f hf q
        (fun _ => rfl) γ hDeck hShort).1
      exact neg_injective (hInj ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ he)
    let P' := conjugator γ⁻¹ hγ'
    have hSeparated' (i : ι) :
        (∀ c : Γ, ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers ((γ⁻¹ : Γ) : SL(2, ℝ))) ∨
        ∃ r : ℝ, (δ i = γ⁻¹ ∨ δ i = (γ⁻¹ : Γ)⁻¹) ∧
          (∀ t : unitInterval, (originalFermiSecantChart P' (Lδ i t)).im = r) ∧
          (r < -R ∨ ∀ t, (originalFermiSecantChart P' (q' t)).im < r) := by
      rcases hSeparated i with hExclude | ⟨r,hSame,hRadius,hSide⟩
      · left
        intro c
        rw [Subgroup.coe_inv,Subgroup.zpowers_inv]
        exact hExclude c
      · right
        have hSame' : δ i = γ⁻¹ ∨ δ i = (γ⁻¹ : Γ)⁻¹ := by
          simpa only [inv_inv,or_comm] using hSame
        have hRadius' (t : unitInterval) : (originalFermiSecantChart P' (Lδ i t)).im = -r := by
          rw [original_fermi_radius_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' (Lδ i t),hRadius t]
        refine ⟨-r,hSame',hRadius',?_⟩
        rcases hSide with ⟨_,hBelow⟩ | ⟨hAbove,_⟩
        · right
          intro t
          rw [original_fermi_radius_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' (q' t)]
          exact neg_lt_neg (hBelow (-t))
        · exact Or.inl (neg_lt_neg hAbove)
    have hParallel : range (fun s : ℝ => P' • fermiPoint (-R) s) =
        range (fun s : ℝ => P • fermiPoint R s) :=
      original_fermi_parallel_range_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' R
    have hRailEq : range (fun s : ℝ => π (P' • fermiPoint (-R) s)) = Rail := by
      change range (π ∘ fun s : ℝ => P' • fermiPoint (-R) s) = range (π ∘ fun s : ℝ => P • fermiPoint R s)
      rw [range_comp,range_comp,hParallel]
    have hProjEq : range (π ∘ q') = range (π ∘ q) := by
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,rfl⟩
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,by simp only [Function.comp_apply,q',neg_neg]⟩
    have hOuter' (t : ℝ) : -R < (originalFermiSecantChart P' (q' t)).im := by
      rw [original_fermi_radius_of_inverse_deck (γ : SL(2, ℝ)) hγ hγ' (q' t)]
      exact neg_lt_neg (hInner (mem_range_self (-t)))
    have hRail' : range (fun s : ℝ => π (P' • fermiPoint (-R) s)) ⊆ interior (imageDomain Γ C) := by
      rw [hRailEq]
      exact hRail
    have hDis' : Disjoint (range (π ∘ q')) (range (fun s : ℝ => π (P' • fermiPoint (-R) s))) := by
      rw [hRailEq,hProjEq]
      exact hDis
    have hFixedq' (i : ι) : Disjoint (fixed i).trace (range (π ∘ q')) := by
      rw [hProjEq]
      exact hFixedq i
    have hFixedRail' (i : ι) : Disjoint (fixed i).trace (range (fun s : ℝ => π (P' • fermiPoint (-R) s))) := by
      rw [hRailEq]
      exact hFixedRail i
    obtain ⟨M,w',hMove,_,_,_,_,hRange,hFix⟩ :=
      exists_actual_original_outer_fermi_parallel_placement_with_separated_companions Δ F z hz γ⁻¹ hγ' (-R) hTube'
        q' hq' hReg' hSimple' hDeck' (fun t => hInterior (-t)) fixed hNonNull δ Lδ hLiftδ hEndδ
        hRail' hDis' hFixedq' hFixedRail' hOuter' hSeparated'
    let w (t : ℝ) := M.coverLift (1,q t)
    obtain ⟨hw,hwReg,hwSimple⟩ := M.regular_endpoint_coverLift q hq hReg
    have hwDeck (t : ℝ) : w (t+1) = γ • w t := by
      change M.coverLift (1,q (t+1)) = _
      rw [hDeck,M.coverLift_smul]
    have hW (t : ℝ) : w t = w' (-t) := by simpa only [w,q',neg_neg] using (hMove (-t)).symm
    have hRangeW : range w = range w' := by
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,(hW t).symm⟩
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,by simpa only [neg_neg] using hW (-t)⟩
    exact ⟨M,w,fun _ => rfl,hwDeck,hw,hwReg,hwSimple _ hSimple,hRangeW.trans (hRange.trans hParallel),hFix⟩
  · apply exists_actual_original_outer_fermi_parallel_placement_with_separated_companions Δ F z hz γ hγ R hTube
      q hq hReg hSimple hDeck hInterior fixed hNonNull δ Lδ hLiftδ hEndδ hRail hDis hFixedq hFixedRail
      (fun t => hOuter (mem_range_self t))
    intro i
    rcases hSeparated i with hExclude | ⟨r,hSame,hRadius,hSide⟩
    · exact Or.inl hExclude
    · refine Or.inr ⟨r,hSame,hRadius,?_⟩
      rcases hSide with ⟨hBelow,_⟩ | ⟨_,hAbove⟩
      · exact Or.inl hBelow
      · exact Or.inr hAbove

include hz in
/-- Place a disjoint original contour exactly on its interior Fermi
parallel, selecting its actual physical side and preserving every
companion whose deck class is excluded from the active cyclic carrier. -/
theorem exists_actual_original_fermi_parallel_placement_of_disjoint {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R : ℝ)
    (hTube : |R| < Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (hExclude : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) :
    let P := conjugator γ hγ
    let Rail := range (fun s : ℝ => π (P • fermiPoint R s))
    Rail ⊆ interior (imageDomain Γ C) →
    Disjoint (range (π ∘ q)) Rail →
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ i, Disjoint (fixed i).trace Rail) →
    ∃ (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  dsimp only
  intro hRail hDis hFixedq hFixedRail
  exact exists_actual_original_fermi_parallel_placement_with_separated_companions Δ F z hz γ hγ R hTube
    q hq hReg hSimple hDeck hInterior fixed hNonNull δ Lδ hLiftδ hEndδ hRail hDis hFixedq hFixedRail
    (fun i => Or.inl (hExclude i))

end WP.Spectral.RelativeGeodesic
