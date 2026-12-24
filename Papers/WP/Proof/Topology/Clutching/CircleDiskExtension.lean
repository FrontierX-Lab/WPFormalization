import Papers.WP.Proof.Topology.Clutching.CircleRealArgument
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace WP.CircleLift
open Set Topology

theorem boundaryPoint_isClosedEmbedding : IsClosedEmbedding boundaryPoint :=
  boundaryPoint_continuous.isClosedEmbedding
    (fun _ _ h => Circle.ext (congrArg (fun p : ClosedDisk => (p:ℂ)) h))

theorem exists_real_disk_extension (A : C(Circle,ℝ)) :
    ∃ F : C(ClosedDisk,ℝ),∀ z,F (boundaryPoint z)=A z := by
  obtain ⟨F,hF⟩ := A.exists_extension boundaryPoint_isClosedEmbedding
  exact ⟨F,fun z => DFunLike.congr_fun hF z⟩

/-- A zero-winding actual boundary map extends over the actual disk by extending its
constructed continuous argument with Mathlib's Tietze theorem and exponentiating. -/
theorem exists_circle_disk_extension (g : C(Circle,Circle)) (h : winding (normalizedLoop g)=0) :
    ∃ G : C(ClosedDisk,Circle),∀ z,G (boundaryPoint z)=g z := by
  obtain ⟨F,hF⟩ := exists_real_disk_extension (circleArgument g h)
  refine ⟨⟨fun z => Circle.exp (F z),Circle.exp.continuous.comp F.continuous⟩,?_⟩
  intro z
  change Circle.exp (F (boundaryPoint z)) = g z
  rw [hF,circleArgument_lifts]

theorem circle_disk_extension_iff_winding_zero (g : C(Circle,Circle)) :
    (∃ G : C(ClosedDisk,Circle),∀ z,G (boundaryPoint z)=g z) ↔ winding (normalizedLoop g)=0 := by
  constructor
  · rintro ⟨G,hG⟩
    have hg : g=boundaryMap G := DFunLike.ext _ _ (fun z => (hG z).symm)
    rw [hg]
    exact boundary_winding_zero G
  · exact exists_circle_disk_extension g

theorem circle_argument_exists_iff_winding_zero (g : C(Circle,Circle)) :
    (∃ A : C(Circle,ℝ),∀ z,Circle.exp (A z)=g z) ↔ winding (normalizedLoop g)=0 := by
  constructor
  · rintro ⟨A,hA⟩
    obtain ⟨F,hF⟩ := exists_real_disk_extension A
    apply (circle_disk_extension_iff_winding_zero g).mp
    refine ⟨⟨fun z => Circle.exp (F z),Circle.exp.continuous.comp F.continuous⟩,?_⟩
    intro z
    change Circle.exp (F (boundaryPoint z))=g z
    rw [hF,hA]
  · intro h
    exact ⟨circleArgument g h,circleArgument_lifts g h⟩

end WP.CircleLift
