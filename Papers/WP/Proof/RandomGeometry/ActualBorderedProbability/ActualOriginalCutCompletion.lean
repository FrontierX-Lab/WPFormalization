import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Completion

/-! Actual cut components are nonempty, so their intrinsic metric
completion is determined by their original ambient open image. -/

noncomputable section
set_option autoImplicit false

open Set

universe u v w z

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.V5.Stage1.IntrinsicCompletion

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n r : ℕ}
  {o : T.Orbit g n r} {x : G.Moduli g n (fun _ => 0)}
  {κ : Fin r → H.Primitive g n x} {hκ : T.orbitMem o x κ}

/-- An actual component has a point in its physical open image because its
index names one of the connected components of the genuine complement. -/
theorem actual_cut_component_interior_image_nonempty
    (C : CutComponentRealization A T o x κ hκ) (c : Fin (T.cut o).components) :
    ((C.piece c).point '' intrinsicInterior (C.piece c).model).Nonempty := by
  obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe (C.componentEquiv.symm c)
  refine ⟨p.val,?_⟩
  rw [C.image_eq]
  exact ⟨p.property,(congrArg C.componentEquiv hp).trans (C.componentEquiv.apply_symm_apply c)⟩

/-- The completion of an intrinsic piece with the same actual open image
is that component's physical completion. -/
theorem actual_cut_completion_realization
    (hc : (A.model g n x).surface.domain = univ) (Q : IntrinsicPiece (A.model g n x))
    (D : IntrinsicRegionData (A.model g n x) Q)
    (BD : IntrinsicBoundaryData (A.model g n x) Q)
    (C : CutComponentRealization A T o x κ hκ)
    (AR : ∀ c, IntrinsicRegionData (A.model g n x) (C.piece c))
    (BR : ∀ c, IntrinsicBoundaryData (A.model g n x) (C.piece c)) :
    CutCompletionRealization hc Q D BD C AR BR where
  completion c hEq := by
    have h := actual_cut_component_interior_image_nonempty C c
    rw [←hEq] at h
    obtain ⟨_,p,hp,_⟩ := h
    exact same_actual_open_image_completion hc Q (C.piece c) ⟨p,hp⟩ hEq

end WP.V5.GenuineChildCut
