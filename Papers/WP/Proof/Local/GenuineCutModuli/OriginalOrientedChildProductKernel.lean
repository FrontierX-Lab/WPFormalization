import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildRestrictionSurjective
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberOrbitRepresentatives

/-! The true kernel of original child restriction consists precisely
of the original chamberwise-inner geometric markings. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (M : GeometricMarkingGroup P)
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (i₀ : Fin r)

local notation "Γ" => R.val
local notation "a" => nativeReferencePSLAxis Γ l ∘ κ
local notation "hS" => nativeReferencePSLAxes_simple Γ l κ hs hd
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "V" c:max => originalNativeRegluingChamber R l P κ hi hs hd hf c
local notation "H" c:max => componentStabilizer Γ a (V c)
local notation "T" => referenceOrderedOrientedStabilizer M a

include i₀ in
/-- Trivial original child outer action is exactly an inner action on all
original lifted chamber stabilizers of the finite cut tree. -/
theorem original_child_product_kernel_iff_chamberwise_inner
    {S : Fin (D).components → CofiniteSurfaceGroup} {m : Fin (D).components → ℕ}
    (Q : ∀ c, PeripheralSystem (S c).val (m c)) (N : ∀ c, GeometricMarkingGroup (Q c))
    (J : ∀ c : Fin (D).components, Deck (S c).val ≃* H c)
    (K : Fin (D).components → ℍ ≃ₜ ℍ) (hK : ∀ c, IsotopicToIdentity (K c))
    (hJ : ∀ c (d : Deck (S c).val) x, K c ((d : PSL2) • x) = ((J c d).val : PSL2) • K c x)
    (hWords : ∀ c i,
      (∃ j, pslConjugateOrInverse (P.generator j) (J c ((Q c).generator i)).val) ∨
      (∃ j, pslConjugateOrInverse (a j).deck (J c ((Q c).generator i)).val))
    (φ : T →* (∀ c : Fin (D).components, MappingClass (Q c) (N c)))
    (hΦ : ∀ (k : T) (f : M.geometricAut) (_ : mappingClassOf P M f = k.val.val)
      (E : OriginalOrientedBasedCutTransport R a f.val)
      (c : Fin (D).components) (d : Deck Γ) (hd : E.chambers (V c) = d • V c),
      φ k c = mappingClassOf (Q c) (N c)
        (originalRelativeChildAut P a hS (Q c) M (N c) (V c) (J c) (K c)
          (hK c) (hJ c) (hWords c) f E d hd))
    (k : T) (f : M.geometricAut) (hClass : mappingClassOf P M f = k.val.val)
    (E : OriginalOrientedBasedCutTransport R a f.val) :
    φ k = 1 ↔ ∀ v : Vertex Γ a, ∃ d : Deck Γ, ∀ b : Deck Γ,
      b • v = v → f.val b = d * b * d⁻¹ := by
  let u (c : Fin (D).components) (d : Deck Γ) (hd : E.chambers (V c) = d • V c) :=
    originalRelativeChildAut P a hS (Q c) M (N c) (V c) (J c) (K c) (hK c) (hJ c) (hWords c) f E d hd
  constructor
  · intro h
    apply original_native_regluing_inner_on_all_vertices R l P κ hi hs hd hf f.val
    intro c
    obtain ⟨d,hd⟩ := E.exists_return_deck hS i₀ (V c)
    have hC : φ k c = 1 := congrFun h c
    have hOne : mappingClassOf (Q c) (N c) (u c d hd) = 1 :=
      (hΦ k f hClass E c d hd).symm.trans hC
    let : (N c).inner.Normal := (N c).inner_normal
    have hInner : u c d hd ∈ (N c).inner := (QuotientGroup.eq_one_iff _).mp hOne
    obtain ⟨b,hb⟩ := ((N c).inner_mem _).mp hInner
    refine ⟨d*(J c b).val,fun e he => ?_⟩
    let w : H c := ⟨e,(mem_componentStabilizer_iff Γ a (V c) e).mpr he⟩
    let x := (J c).symm w
    have hEval := congrArg (fun g : MulAut (Deck (S c).val) => g x) hb
    have hWord := congrArg (fun y : Deck (S c).val => (J c y).val) hEval
    change ((J c) ((J c).symm ((originalRelativeChamberMarking Γ a f.val E.chambers E.equivariant
      (V c) d hd) ((J c) x)))).val = ((J c) (b*x*b⁻¹)).val at hWord
    rw [(J c).apply_symm_apply,show (J c) x = w from (J c).apply_symm_apply w,map_mul,map_mul,map_inv] at hWord
    have hx : ((J c) x).val = e := congrArg Subtype.val ((J c).apply_symm_apply w)
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,hx] at hWord
    change d⁻¹ * f.val e * d = (J c b).val * e * (J c b).val⁻¹ at hWord
    calc
      _ = d*(d⁻¹*f.val e*d)*d⁻¹ := by group
      _ = _ := by rw [hWord]; group
  · intro h
    funext c
    obtain ⟨d,hd⟩ := h (V c)
    have hNoncyc := original_marked_chamber_stabilizer_noncyclic Γ a (V c) (S c) (J c)
    have hWords (b : H c) : f.val b.val = d * ((1 : MulAut (H c)) b).val * d⁻¹ :=
      hd b.val ((mem_componentStabilizer_iff Γ a (V c) b.val).mp b.property)
    have hRet := original_chamber_return_of_reglued_words Γ a hS (V c) hNoncyc
      f.val E.chambers E.equivariant d 1 hWords
    have he : u c d hRet = 1 := by
      apply Subtype.ext
      apply MulEquiv.ext
      intro x
      apply (J c).injective
      change (J c) ((J c).symm (originalRelativeChamberMarking Γ a f.val E.chambers E.equivariant
        (V c) d hRet ((J c) x))) = (J c) x
      rw [(J c).apply_symm_apply]
      apply Subtype.ext
      change d⁻¹*f.val ((J c) x).val*d = ((J c) x).val
      rw [hWords]
      change d⁻¹*(d*((J c) x).val*d⁻¹)*d = _
      group
    change φ k c = 1
    rw [hΦ k f hClass E c d hRet]
    change mappingClassOf (Q c) (N c) (u c d hRet) = 1
    rw [he,map_one]

end WP.V5.Local.CutTree
