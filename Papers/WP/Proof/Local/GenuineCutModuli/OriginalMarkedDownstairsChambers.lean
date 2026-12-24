import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedChamberTransport
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspUniqueness

/-! The actual equivariant upstairs chamber permutation descends to the
original components, and transports their exact stabilizers and cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
  (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
    E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))

include hE in
/-- An equivariant actual upstairs permutation matches the precise
stabilizers of the two genuine original connected components. -/
def original_marked_componentStabilizerEquiv (c : Vertex Γ cut) :
    componentStabilizer Γ cut c ≃* componentStabilizer Γ cut (E c) where
  toFun g := ⟨f g.val,by
    apply (mem_componentStabilizer_iff Γ cut (E c) (f g.val)).mpr
    rw [← hE,(mem_componentStabilizer_iff Γ cut c g.val).mp g.property]⟩
  invFun g := ⟨f.symm g.val,by
    apply (mem_componentStabilizer_iff Γ cut c (f.symm g.val)).mpr
    apply E.injective
    rw [hE,f.apply_symm_apply]
    exact (mem_componentStabilizer_iff Γ cut (E c) g.val).mp g.property⟩
  left_inv g := Subtype.ext (f.symm_apply_apply g.val)
  right_inv g := Subtype.ext (f.apply_symm_apply g.val)
  map_mul' g d := Subtype.ext (map_mul f g.val d.val)

variable (hs : IsSimpleCut Γ cut)

include hE hs in
private theorem original_marked_chamber_orbit_iff (c d : Vertex Γ cut) :
    downstairsComponent Γ cut (E c) = downstairsComponent Γ cut (E d) ↔
      downstairsComponent Γ cut c = downstairsComponent Γ cut d := by
  rw [Classical.downstairs_component_orbit Γ cut hs,Classical.downstairs_component_orbit Γ cut hs]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨f.symm g,E.injective ?_⟩
    rwa [hE,f.apply_symm_apply]
  · rintro ⟨g,hg⟩
    exact ⟨f g,(hE g c).symm.trans (congrArg E hg)⟩

include hE hs in
/-- The equivariant permutation of the genuine cut tree acts on the
original downstairs complementary components. -/
def original_marked_downstairs_chamber_equiv : DownstairsVertex Γ cut ≃ DownstairsVertex Γ cut := by
  let up (y : DownstairsVertex Γ cut) := (downstairsComponent_surjective Γ cut y).choose
  have hUp (y : DownstairsVertex Γ cut) : downstairsComponent Γ cut (up y) = y :=
    (downstairsComponent_surjective Γ cut y).choose_spec
  let e (y : DownstairsVertex Γ cut) := downstairsComponent Γ cut (E (up y))
  refine Equiv.ofBijective e ⟨fun x y h => ?_,fun y => ?_⟩
  · exact (hUp x).symm.trans (((original_marked_chamber_orbit_iff Γ cut f E hE hs _ _).mp h).trans (hUp y))
  · let c := E.symm (up y)
    let x := downstairsComponent Γ cut c
    refine ⟨x,?_⟩
    have h := (original_marked_chamber_orbit_iff Γ cut f E hE hs (up x) c).mpr (hUp x)
    change e x = y
    exact h.trans (by dsimp [c]; rw [E.apply_symm_apply,hUp])

include hE hs in
/-- The downstairs action is the projected action on every genuine lift. -/
theorem original_marked_downstairs_chamber_equiv_apply (c : Vertex Γ cut) :
    original_marked_downstairs_chamber_equiv Γ cut f E hE hs (downstairsComponent Γ cut c) =
      downstairsComponent Γ cut (E c) :=
  (original_marked_chamber_orbit_iff Γ cut f E hE hs _ _).mpr
    (downstairsComponent_surjective Γ cut (downstairsComponent Γ cut c)).choose_spec

include hE hs in
/-- An original marked parabolic class fixes the same downstairs cusp
vertex under the true oriented cut-tree permutation. -/
theorem original_marked_downstairs_cusp_fixed (p d : Deck Γ) (hp : IsParabolicPSL (p : PSL2))
    (hWord : f p = d*p*d⁻¹) (c : Vertex Γ cut) (hc : componentAction Γ cut p c = c) :
    original_marked_downstairs_chamber_equiv Γ cut f E hE hs (downstairsComponent Γ cut c) =
      downstairsComponent Γ cut c := by
  have hf : f p • (E c) = E c := (hE p c).symm.trans (congrArg E hc)
  let c' : Vertex Γ cut := d⁻¹ • E c
  have hFix : componentAction Γ cut p c' = c' := by
    change p • (d⁻¹ • E c) = d⁻¹ • E c
    have hG : p*d⁻¹ = d⁻¹*f p := by rw [hWord]; group
    rw [← mul_smul,hG,mul_smul,hf]
  obtain ⟨y,_,hUniq⟩ := parabolic_fixes_unique_native_component Γ cut hs p hp
  have he : c' = c := (hUniq c' hFix).trans (hUniq c hc).symm
  have hC : componentAction Γ cut d c = E c := by
    change d • c = E c
    exact (congrArg (d • ·) he.symm).trans (smul_inv_smul d (E c))
  rw [original_marked_downstairs_chamber_equiv_apply]
  exact ((Classical.downstairs_component_orbit Γ cut hs c (E c)).mpr ⟨d,hC⟩).symm

end WP.V5.Local.CutTree
