import Papers.WP.Proof.Geometry.ActualShortCollarSelection.Constants
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveGeometry
import Papers.WP.Proof.Geometry.HyperbolicClassDisplacement

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ShortCollarSelection
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open PrimitiveAxisBridge Axial Axial.Classification FreeLoops
open WP.Geometry.HyperbolicThin
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The complete ORIGINAL length-defined finite catalogue. Nothing is
selected from a smaller support list or assumed finite as a new field. -/
def allShortClasses (hfinite:OrbitSurface.area Γ univ≠⊤):Finset (Classes.Primitive Γ):=
  ActualSurface.shortClassesOfFiniteArea Γ hfinite collarDelta

lemma mem_allShortClasses (hfinite:OrbitSurface.area Γ univ≠⊤) (c:Classes.Primitive Γ):
    c∈allShortClasses Γ hfinite ↔ Classes.length Γ c≤collarDelta:=
  ActualSurface.mem_shortClassesOfFiniteArea Γ hfinite collarDelta c

omit [DiscreteTopology Γ] in
lemma classDeck_length (c:Classes.Primitive Γ):
    translationLength (classDeck Γ c)=Classes.length Γ c:=
  (representedAxis_period_eq Γ (Classes.representative Γ c) (classDeck Γ c)
    ((deckEquiv Γ).apply_symm_apply _).symm).symm

omit [DiscreteTopology Γ] in
lemma classDeck_primitive (c:Classes.Primitive Γ):
    ∀a:Γ,∀m:ℕ,2 ≤ m → a ^ m ≠ classDeck Γ c:=by
  intro a m hm he
  apply (Classes.representative Γ c).primitive (deckEquiv Γ a) m hm
  rw [←map_pow,he]
  exact (deckEquiv Γ).apply_symm_apply _

lemma all_short_actual_loop_simple (hfinite:OrbitSurface.area Γ univ≠⊤)
    (c:Classes.Primitive Γ) (hc:c∈allShortClasses Γ hfinite):
    (primitiveLoop Γ (Classes.representative Γ c)).Simple:=by
  apply raw_short_primitiveLoop_simple Γ (Classes.representative Γ c)
  exact ((mem_allShortClasses Γ hfinite c).mp hc).trans_lt collarDelta_lt_half

/-- Original period, real hyperbolic deck and primitivity for EVERY
catalogued class, with no separately supplied representative geometry. -/
theorem all_short_same_deck_data (hfinite:OrbitSurface.area Γ univ≠⊤)
    (c:Classes.Primitive Γ) (hc:c∈allShortClasses Γ hfinite):
    0<translationLength (classDeck Γ c) ∧
    translationLength (classDeck Γ c)≤collarDelta ∧
    (primitiveLoop Γ (Classes.representative Γ c)).Simple ∧
    (∀a:Γ,∀m:ℕ,2 ≤ m → a ^ m ≠ classDeck Γ c):=by
  refine ⟨translationLength_pos _ (classDeck_hyperbolic Γ c),?_,
    all_short_actual_loop_simple Γ hfinite c hc,classDeck_primitive Γ c⟩
  rw [classDeck_length Γ c]
  exact (mem_allShortClasses Γ hfinite c).mp hc
end WP.V5.Spectral.ShortCollarSelection
