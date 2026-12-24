import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualBoundaryLiftTransport
import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualOuterAnnulusTrimmedInterior

/-! All original physical boundary collars have pairwise disjoint images in
the SAME child quotient. Equal original classes retain both boundary sides;
the proof uses genuine signed deck normalization and freeness, not a label
count or an assumed disjoint-family field. -/

noncomputable section

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicCollar

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F)

include hs hd hz

theorem actual_boundary_standard_collar_images_disjoint (i j : BoundaryCutLift Gamma F z)
    (hne : boundaryCutLiftComponent Gamma F z i ≠ boundaryCutLiftComponent Gamma F z j) :
    Disjoint
      (OrbitSurface.projection (pieceGroup Gamma F z) ''
        ((actualCutLiftFermiChart Gamma i.val.1.val i.val.2).symm ''
          {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma i.val.1.val / 2))}))
      (OrbitSurface.projection (pieceGroup Gamma F z) ''
        ((actualCutLiftFermiChart Gamma j.val.1.val j.val.2).symm ''
          {p : Plane | |p.1| <
            Real.arsinh (1 / Real.sinh (Classes.length Gamma j.val.1.val / 2))})) := by
  let K := pieceGroup Gamma F z
  let c := i.val.1.val
  let d := j.val.1.val
  let e := actualCutLiftFermiChart Gamma c i.val.2
  let f := actualCutLiftFermiChart Gamma d j.val.2
  have hproj (a : Classes.Primitive Gamma) (delta : Gamma) (p : Plane) :
      OrbitSurface.projection Gamma ((actualCutLiftFermiChart Gamma a delta).symm p) =
        OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma a).symm p) := by
    rw [actualCutLiftFermiChart_symm]
    simpa only [Subgroup.smul_def] using OrbitSurface.projection_smul Gamma delta
      ((actualPrimitiveFermiChart Gamma a).symm p)
  apply disjoint_left.mpr
  rintro q ⟨_, ⟨p, hp, rfl⟩, he⟩ ⟨_, ⟨r, hr, rfl⟩, hf⟩
  change |p.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)) at hp
  change |r.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma d / 2)) at hr
  have hK : OrbitSurface.projection K (e.symm p) = OrbitSurface.projection K (f.symm r) :=
    he.trans hf.symm
  have hG := congrArg (ambientMap Gamma F z) hK
  rw [ambientMap_project, ambientMap_project, hproj, hproj] at hG
  by_cases hcd : c = d
  · have hr' : |r.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)) := by
      rwa [← hcd] at hr
    let w := Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))
    let a := (max |p.1| |r.1| + w) / 2
    have hm : max |p.1| |r.1| < w := max_lt hp hr'
    have hma : max |p.1| |r.1| < a := by dsimp only [a]; linarith
    have haw : a < w := by dsimp only [a]; linarith
    have hpA : p.1 ∈ Icc (-a) a := abs_le.mp ((le_max_left _ _).trans hma.le)
    have hrA : r.1 ∈ Icc (-a) a := abs_le.mp ((le_max_right _ _).trans hma.le)
    have hwidth : ∀ t ∈ Icc (-a) a, |t| < w :=
      fun _ ht => (abs_le.mpr ht).trans_lt haw
    have hpn := actual_caller_projection_normalize_angle Gamma F hs hd z hz c i.val.1.property
      i.val.2 i.property p
    have hrn := actual_caller_projection_normalize_angle Gamma F hs hd z hz d j.val.1.property
      j.val.2 j.property r
    have hKn := hpn.trans (hK.trans hrn.symm)
    have hGn := congrArg (ambientMap Gamma F z) hKn
    rw [ambientMap_project, ambientMap_project, hproj, hproj, ← hcd] at hGn
    have hpoints := actual_primitive_closed_cell_projection_inj Gamma c (hs c i.val.1.property)
      (-a) a hwidth
      ⟨(p.1, Int.fract p.2), ⟨hpA, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩
      ⟨(r.1, Int.fract r.2), ⟨hrA, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩ hGn
    obtain ⟨eta, heta⟩ := (OrbitSurface.projection_eq_iff K _ _).mp hKn
    rw [actualCutLiftFermiChart_symm, actualCutLiftFermiChart_symm, ← hcd, ← hpoints] at heta
    let etaG : Gamma := ⟨eta.val, pieceGroup_le Gamma F z eta.property⟩
    have hdeltaG : etaG * i.val.2 = j.val.2 := by
      apply IsCancelSMul.right_cancel _ _
        ((actualPrimitiveFermiChart Gamma c).symm (p.1, Int.fract p.2))
      simpa only [Subgroup.coe_mul, mul_smul, Subgroup.smul_def] using heta
    have hdelta : (eta : SL(2, ℝ)) * (i.val.2 : SL(2, ℝ)) = (j.val.2 : SL(2, ℝ)) :=
      congrArg (fun a : Gamma => (a : SL(2, ℝ))) hdeltaG
    exact hne (actual_boundary_component_eq_of_lift_transport Gamma F z i j hcd eta hdelta)
  · have hdisj := primitiveAxis_standard_collars_disjoint Gamma
      (Classes.representative Gamma c) (Classes.representative Gamma d)
      (primitiveLoop_simple_of_period_inj Gamma _ (hs c i.val.1.property))
      (primitiveLoop_simple_of_period_inj Gamma _ (hs d j.val.1.property))
      (hd c i.val.1.property d j.val.1.property hcd)
    have hpG := actual_class_Fermi_standard_tube Gamma c
      ((actualPrimitiveFermiChart Gamma c).symm p) (by rwa [Homeomorph.apply_symm_apply])
    have hrG := actual_class_Fermi_standard_tube Gamma d
      ((actualPrimitiveFermiChart Gamma d).symm r) (by rwa [Homeomorph.apply_symm_apply])
    exact disjoint_left.mp hdisj hpG (hG.symm ▸ hrG)

theorem actual_all_native_standard_collar_images_pairwise :
    Pairwise (fun k l : ConnectedComponents
      (boundary (pieceGroup Gamma F z) (pieceDomain Gamma F z)) =>
      Disjoint
        (OrbitSurface.projection (pieceGroup Gamma F z) ''
          ((actualCutLiftFermiChart Gamma (boundaryComponentLift Gamma F hs hd z hz k).val.1.val
            (boundaryComponentLift Gamma F hs hd z hz k).val.2).symm ''
            {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh
              (finiteCutBoundaryPeriod Gamma F hs hd z hz k / 2))}))
        (OrbitSurface.projection (pieceGroup Gamma F z) ''
          ((actualCutLiftFermiChart Gamma (boundaryComponentLift Gamma F hs hd z hz l).val.1.val
            (boundaryComponentLift Gamma F hs hd z hz l).val.2).symm ''
            {p : Plane | |p.1| < Real.arsinh (1 / Real.sinh
              (finiteCutBoundaryPeriod Gamma F hs hd z hz l / 2))}))) := by
  intro k l hkl
  apply actual_boundary_standard_collar_images_disjoint Gamma F hs hd z hz
    (boundaryComponentLift Gamma F hs hd z hz k) (boundaryComponentLift Gamma F hs hd z hz l)
  rwa [boundaryComponentLift_spec, boundaryComponentLift_spec]

end WP.V5.Stage1.FermiCollar
