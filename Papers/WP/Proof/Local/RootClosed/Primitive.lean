import Papers.WP.Proof.Local.RootClosed.Vertex

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree

/-- Primitive elements of a ROOT-CLOSED actual subgroup are precisely the
ambient primitive elements it contains. Both sides use actual group powers. -/
theorem primitive_in_root_closed_subgroup (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))
    (hRoot : ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b^m ∈ H → b ∈ H) (a : H) :
    Primitive a ↔ NativePrimitive Gamma (a : Deck Gamma) := by
  constructor
  · intro ha
    refine ⟨fun he => ha.1 (Subtype.ext he),?_⟩
    intro b m hm he
    have hb : b ∈ H := hRoot b m (by omega) (he.symm ▸ a.property)
    exact ha.2 ⟨b,hb⟩ m hm (Subtype.ext he)
  · intro ha
    refine ⟨fun he => ha.1 (congrArg (fun b : H => (b : Deck Gamma)) he),?_⟩
    intro b m hm he
    exact ha.2 b m hm (congrArg (fun d : H => (d : Deck Gamma)) he)

theorem component_primitive_iff_ambient (Gamma : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Gamma)
    (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut) (a : componentStabilizer Gamma cut c) :
    Primitive a ↔ NativePrimitive Gamma (a : Deck Gamma) :=
  primitive_in_root_closed_subgroup Gamma _ (fun b m hm => componentStabilizer_root_closed Gamma cut hs c b m hm) a

/-- The native primitive predicate agrees with the unchanged actual PSL
ambient primitive predicate. No closed-geodesic catalog drops parabolics. -/
theorem native_primitive_iff_psl (Gamma : SurfaceGroup) (a : Deck Gamma) :
    NativePrimitive Gamma a ↔ IsPrimitiveIn Gamma.val.group (a : PSL2) := by
  constructor
  · intro ha
    refine ⟨a.property,fun he => ha.1 (Subtype.ext he),?_⟩
    intro b hb m hm he
    exact ha.2 ⟨b,hb⟩ m hm (Subtype.ext he)
  · intro ha
    refine ⟨fun he => ha.2.1 (congrArg (fun b : Deck Gamma => (b : PSL2)) he),?_⟩
    intro b m hm he
    exact ha.2.2 b b.property m hm (congrArg (fun d : Deck Gamma => (d : PSL2)) he)

end WP.V5.Local.RootClosed
