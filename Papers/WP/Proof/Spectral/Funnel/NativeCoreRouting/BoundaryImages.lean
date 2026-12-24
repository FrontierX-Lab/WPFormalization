import Papers.WP.Proof.Spectral.Funnel.NativeCoreRouting.CrossUniverseFilling

/-! OWN actual one-boundary image, across independent universes. All indices
belong to complete physical boundary realizations; no cusp/genus label or
primitive/filling correspondence is stipulated as a new interface field. -/
noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.Spectral.NativeCoreRouting
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry

lemma one_boundary_trace (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B)
    (hb : B.boundaries=1) (j : Fin B.boundaries) :
    B.curves.trace (R.curve j)=intrinsicBoundary B := by
  rw [←R.cover]
  ext p
  constructor
  · intro hp
    exact mem_iUnion.mpr ⟨j,hp⟩
  · intro hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hij : i=j := by apply Fin.ext;have hi:=i.isLt;have hj:=j.isLt;omega
    exact hij ▸ hi

lemma image_boundary_of_iff {B : BorderedGeometry.{u,v}} {E : BorderedGeometry.{w,z}}
    (e : B.surface.Point ≃ₜ E.surface.Point)
    (h : ∀ p,p∈intrinsicBoundary B ↔ e p∈intrinsicBoundary E) :
    e '' intrinsicBoundary B=intrinsicBoundary E := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (h p).mp hp
  · intro hq
    refine ⟨e.symm q,(h (e.symm q)).mpr ?_,e.apply_symm_apply q⟩
    simpa only [e.apply_symm_apply] using hq

lemma one_boundary_trace_image {B : BorderedGeometry.{u,v}} {E : BorderedGeometry.{w,z}}
    (e : B.surface.Point ≃ₜ E.surface.Point)
    (h : ∀ p,p∈intrinsicBoundary B ↔ e p∈intrinsicBoundary E)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (hB : B.boundaries=1) (hE : E.boundaries=1)
    (i : Fin B.boundaries) (j : Fin E.boundaries) :
    e '' B.curves.trace (R.curve i)=E.curves.trace (Q.curve j) := by
  rw [one_boundary_trace B R hB i,one_boundary_trace E Q hE j]
  exact image_boundary_of_iff e h

/-- Literal full filling is equivalent under the supplied ACTUAL complete
routes. The source producer constructs all these routes internally. The
proof uses WHOLE complement components, physical circles and proper ends. -/
theorem fullFilling_iff_of_routes
    {B : BorderedGeometry.{u,v}} {E : BorderedGeometry.{w,z}}
    (ep : B.curves.Primitive≃E.curves.Primitive) (fp : B.surface.Point≃ₜ E.surface.Point)
    (ht : ∀ a,E.curves.trace (ep a)=fp '' B.curves.trace a)
    (hb : ∀ p,p∈intrinsicBoundary B ↔ fp p∈intrinsicBoundary E)
    (R : BoundaryRealization B) (Q : BoundaryRealization E)
    (hB : B.boundaries=1) (hE : E.boundaries=1) (g : B.curves.Primitive) :
    FullFilling B R g ↔ FullFilling E Q (ep g) := by
  let i0 : Fin B.boundaries := ⟨0,by rw [hB];exact Nat.zero_lt_one⟩
  let j0 : Fin E.boundaries := ⟨0,by rw [hE];exact Nat.zero_lt_one⟩
  constructor
  · intro hf
    apply fullFilling_of_homeomorph_trace_across fp R Q (fun _=>j0) _ g (ep g) (ht g).symm hf
    intro i
    exact one_boundary_trace_image fp hb R Q hB hE i j0
  · intro hf
    have hb' : ∀ q,q∈intrinsicBoundary E ↔ fp.symm q∈intrinsicBoundary B := by
      intro q
      have h := hb (fp.symm q)
      rw [fp.apply_symm_apply] at h
      exact h.symm
    have ht' : fp.symm '' E.curves.trace (ep g)=B.curves.trace g := by
      rw [ht g,image_image]
      simp only [fp.symm_apply_apply,Set.image_id']
    apply fullFilling_of_homeomorph_trace_across fp.symm Q R (fun _=>i0) _ (ep g) g ht' hf
    intro j
    exact one_boundary_trace_image fp.symm hb' Q R hE hB j i0

end WP.V5.Spectral.NativeCoreRouting
