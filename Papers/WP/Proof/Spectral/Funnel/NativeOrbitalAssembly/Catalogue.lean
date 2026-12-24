import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLOrbital
import Papers.WP.Proof.External.ShortFullFillingGeometry

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Spectral.NativeFullAssembly
open WP.External.HyperbolicPacking WP.V5.Spectral.NativeSLPrimitiveProof Finset

/-- Reindex the actual complete short primitive catalogues, including every
positive repetition. Only the genuine primitive equivalence and physical
length identity are needed; no equality of orbital values is assumed. -/
theorem native_full_orbital_of_primitive_equiv {S : QuotientSurface.{u}} {E : QuotientSurface.{w}}
    (A : PrimitiveGeometry.{u,v} S) (B : PrimitiveGeometry.{w,z} E)
    (e : A.Primitive≃B.Primitive) (hell : ∀a,B.length (e a)=A.length a)
    (f : ℝ→ℝ) (T : ℝ) : nativeFullOrbital A f T=nativeFullOrbital B f T := by
  classical
  unfold nativeFullOrbital
  apply sum_bij (fun a _=>e a)
  · intro a ha
    apply (B.mem_short T _).mpr
    change B.length (e a)≤T
    rw [hell]
    exact (A.mem_short T a).mp ha
  · intro a ha b hb hab
    exact e.injective hab
  · intro b hb
    refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
    apply (A.mem_short T _).mpr
    change A.length (e.symm b)≤T
    rw [←hell,e.apply_symm_apply]
    exact (B.mem_short T b).mp hb
  · intro a ha
    rw [hell]

/-- Reindex the literal FullFilling-filtered finite catalogue. In the final
actual-source consumer, hfill is the independently proved same-core geometric
transport, not a new source field or an assumed orbital identity. -/
theorem filling_catalogue_of_primitive_equiv
    (B : BorderedGeometry.{u,v}) (R : WP.External.ShortFillingGeometry.BoundaryRealization B)
    (E : BorderedGeometry.{w,z}) (Q : WP.External.ShortFillingGeometry.BoundaryRealization E)
    (e : B.curves.Primitive≃E.curves.Primitive)
    (hell : ∀a,E.curves.length (e a)=B.curves.length a)
    (hfill : ∀a,WP.External.ShortFullFillingGeometry.FullFilling B R a ↔
      WP.External.ShortFullFillingGeometry.FullFilling E Q (e a))
    (f : ℝ→ℝ) (T : ℝ) :
    (∑a∈(B.curves.short T).filter (WP.External.ShortFullFillingGeometry.FullFilling B R),
      repeatedOrbitalTerm f T (B.curves.length a))=
    ∑a∈(E.curves.short T).filter (WP.External.ShortFullFillingGeometry.FullFilling E Q),
      repeatedOrbitalTerm f T (E.curves.length a) := by
  classical
  apply sum_bij (fun a _=>e a)
  · intro a ha
    rcases mem_filter.mp ha with ⟨ha,haf⟩
    apply mem_filter.mpr
    constructor
    · apply (E.curves.mem_short T _).mpr
      change E.curves.length (e a)≤T
      rw [hell]
      exact (B.curves.mem_short T a).mp ha
    · exact (hfill a).mp haf
  · intro a ha b hb hab
    exact e.injective hab
  · intro b hb
    refine ⟨e.symm b,?_,e.apply_symm_apply b⟩
    rcases mem_filter.mp hb with ⟨hb,hbf⟩
    apply mem_filter.mpr
    constructor
    · apply (B.curves.mem_short T _).mpr
      change B.curves.length (e.symm b)≤T
      rw [←hell,e.apply_symm_apply]
      exact (E.curves.mem_short T b).mp hb
    · apply (hfill (e.symm b)).mpr
      simpa only [e.apply_symm_apply] using hbf
  · intro a ha
    rw [hell]

end WP.V5.Spectral.NativeFullAssembly
