import Papers.WP.Proof.Local.NativeCoreDeck.Axes

/-! The actual B-union-B-squared closed-word catalogue on a FINITE Nielsen
core. Its domain remains the literal core; no complete finite-area model is
assigned to the infinite funnel extension. Root data stay explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.NativeCoreDeck
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.External.HyperbolicPacking

variable (S : QuotientSurface.{u}) (C : PrimitiveGeometry.{u,v} S) (h : DeckRegularity S)
  (hCore : S.domain=CoreCover.coreDomain (sourceDeck S))
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup S h) W)

def coreClosedWordClass (w : axialWords W) : C.Primitive :=
  C.classOf (axisToSourceOnDomain S h (D w).root (core_axis_in_domain S h hCore (D w).root))

def coreClosedWordCatalog : Finset C.Primitive := Finset.univ.image (coreClosedWordClass S C h hCore W D)

lemma coreClosedWordClass_length (w : axialWords W) :
    C.length (coreClosedWordClass S C h hCore W D w)=(D w).root.period :=
  C.period_class _

lemma coreClosedWordClass_length_le_displacement (w : axialWords W) (z : ℍ) :
    C.length (coreClosedWordClass S C h hCore W D w) ≤ dist z (w.val • z) := by
  rw [coreClosedWordClass_length]
  exact (D w).period_le_word_displacement z

lemma coreClosedWordClass_trace (w : axialWords W) :
    C.trace (coreClosedWordClass S C h hCore W D w)=closedWordTrace S w.val := by
  have he := C.trace_class (axisToSourceOnDomain S h (D w).root
    (core_axis_in_domain S h hCore (D w).root))
  change C.trace (coreClosedWordClass S C h hCore W D w)=S.project '' range (D w).root.axis at he
  rw [he,closedWordTrace,(D w).axisSet_eq]

/-- The literal graph on the finite core consists of exactly the physical
hyperbolic word traces. Parabolics are not inserted as closed geodesics. -/
theorem coreClosedWordCatalog_trace :
    (⋃ gamma ∈ coreClosedWordCatalog S C h hCore W D, C.trace gamma)=
      ⋃ w : axialWords W, closedWordTrace S w.val := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨gamma,hgamma,hp⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hgamma
    exact ⟨w,(coreClosedWordClass_trace S C h hCore W D w) ▸ hp⟩
  · rintro ⟨w,hp⟩
    exact ⟨_,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,
      (coreClosedWordClass_trace S C h hCore W D w).symm ▸ hp⟩

/-- No hidden root choice affects the actual finite-core word graph. -/
theorem coreClosedWordCatalog_trace_independent (E : WordRootFamily (sourceGroup S h) W) :
    (⋃ gamma ∈ coreClosedWordCatalog S C h hCore W D, C.trace gamma)=
      ⋃ gamma ∈ coreClosedWordCatalog S C h hCore W E, C.trace gamma := by
  rw [coreClosedWordCatalog_trace,coreClosedWordCatalog_trace]

end WP.V5.Local.NativeCoreDeck
