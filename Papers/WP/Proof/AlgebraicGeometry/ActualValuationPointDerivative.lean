import Papers.WP.Proof.AlgebraicGeometry.ActualValuationSectionValue
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicDerivative
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! Comparing the logarithmic differential at a field-valued point.
The equality in one affine chart propagates through formally unramified maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

variable {L : Type} [Field L] {N : (Spec (CommRingCat.of L)).Modules}
    {V : Type} [CommRing V] [Algebra V L] (γ : Derivation V L L)
    (τ : Reader N) (c : L)

local notation "A" => actualValuationCanonicalFrame
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (f : Spec (CommRingCat.of L) ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (line F) ≅ N)

private theorem separated : F.prestable.curve.IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

private abbrev inc := actualStableMarkedLogarithmicTwist_inclusion F
  (actualStableCanonicalModuleLine_arbitraryBase F)

private theorem differential_eq {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) :
    ∃ z : Γ(line F,W.val), ∀ a,
      differential F W i a = actualValuationFrameDerivative F W i a • z := by
  let := separated F
  let e := actualCanonicalModuleAtlasLine_sectionFrame (A F) i
  refine ⟨(inc F).app W.val (e.symm 1),fun a => ?_⟩
  let r := actualValuationFrameDerivative F W i a
  let u := actualValuationAtlasDerivative (A F) W.property i a
  have he : u = r • e.symm 1 := by
    apply e.injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
    exact actualValuationAtlasDerivative_readout (A F) W.property i a
  change (inc F).app W.val u = r • (inc F).app W.val (e.symm 1)
  rw [he]
  exact ((inc F).val.app (op W.val)).hom.map_smul r (e.symm 1)

/-- The chosen scalar identifies the pulled differential with a derivation
of the test field on this affine chart. -/
def OnChart {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (e : f ⁻¹ᵁ W.val = ⊤) : Prop :=
  ∀ a, γ (affineTargetSectionMap f e a) = c * value τ f b e (differential F W i a)

set_option maxHeartbeats 1200000 in
-- Extend the equality along the formally unramified homomorphism on the original rings.
private theorem extend {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (e : f ⁻¹ᵁ W.val = ⊤)
    {B : Type} [CommRing B] (ψ : B →+* Γ(F.prestable.curve, W.val))
    (hψ : ψ.FormallyUnramified)
    (h : ∀ a, γ (affineTargetSectionMap f e (ψ a)) =
      c * value τ f b e (differential F W i (ψ a))) :
    OnChart γ τ c F f b W i e := by
  let E := Γ(F.prestable.curve, W.val)
  let _ : Algebra B E := ψ.toAlgebra
  let _ : Algebra.FormallyUnramified B E := hψ
  let _ := actualAffineMapAlgebra (W.property.fromSpec ≫ F.prestable.projection)
  obtain ⟨z,hz⟩ := differential_eq F W i
  let φ := (affineTargetSectionMap f e).hom
  let d := actualValuationFrameDerivative F W i
  let r := value τ f b e z
  have hu (a) : value τ f b e (differential F W i a) = φ (d a) * r := by
    rw [hz,value_smul]
  intro a
  rw [hu]
  refine actualValuationDerivative_unique B φ (fun x => γ (φ x)) (fun x => c * (φ (d x) * r))
    ?_ ?_ ?_ ?_ ?_ a
  · intro x y
    rw [map_add,map_add]
  · intro x y
    rw [map_add,map_add,add_mul,mul_add]
  · intro x y
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  · intro x y
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    ring
  · intro x
    exact (h x).trans (congrArg (c * ·) (hu (ψ x)))

open ActualRelativeCanonicalModuleFrame

private theorem point_restrict {X : Scheme.{0}} (s : Spec (CommRingCat.of L) ⟶ X)
    (U W : X.affineOpens) (k : U.val ≤ W.val) (eU : s ⁻¹ᵁ U.val = ⊤)
    (eW : s ⁻¹ᵁ W.val = ⊤) :
    X.presheaf.map (homOfLE k).op ≫ affineTargetSectionMap s eU = affineTargetSectionMap s eW := by
  apply Spec.map_injective
  apply (cancel_mono W.property.fromSpec).mp
  rw [Spec.map_comp, Category.assoc, W.property.map_fromSpec U.property (homOfLE k).op,
    specMap_affineTargetSectionMap, specMap_affineTargetSectionMap]

private theorem subchart {x z : F.prestable.curve} {W U : F.prestable.curve.affineOpens}
    {i : W.val ≤ (A F x).originalOpen} (j : U.val ≤ (A F z).originalOpen)
    {e : f ⁻¹ᵁ W.val = ⊤} (eU : f ⁻¹ᵁ U.val = ⊤)
    (k : U.val ≤ W.val) :
    OnChart γ τ c F f b W i e ↔ OnChart γ τ c F f b U j eU := by
  let ψ := F.prestable.curve.presheaf.map (homOfLE k).op
  have hψ : ψ.hom.FormallyUnramified := by
    have h : FormallyUnramified (Spec.map ψ) := by
      unfold ψ
      rw [← actualAffineSubopenMap_eq_Spec_map W.property U.property k]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp h
  have he (a) : affineTargetSectionMap f eU (ψ a) = affineTargetSectionMap f e a :=
    ConcreteCategory.congr_hom (point_restrict f U W k eU e) a
  have hv (a) : value τ f b eU (differential F U j (ψ a)) =
      value τ f b e (differential F W i a) := by
    unfold ψ
    rw [← differential_restrict F W U i j k,value_restrict]
  constructor
  · intro h
    apply extend γ τ c F f b U j eU ψ.hom hψ
    intro a
    exact (congrArg γ (he a)).trans ((h a).trans (congrArg (c * ·) (hv a).symm))
  · intro h a
    rw [← he,← hv]
    exact h _

/-- A pointwise comparison in arbitrary actual affine coordinates. -/
def Identifies : Prop :=
  ∀ {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (e : f ⁻¹ᵁ W.val = ⊤), OnChart γ τ c F f b W i e

/-- It suffices to establish the comparison on one affine chart through the point. -/
theorem identifies_of_chart {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (e : f ⁻¹ᵁ W.val = ⊤) (h : OnChart γ τ c F f b W i e) :
    Identifies γ τ c F f b := by
  intro z U j eU
  let := separated F
  let V : F.prestable.curve.affineOpens := ⟨W.val ⊓ U.val,W.property.inf U.property⟩
  have eV : f ⁻¹ᵁ V.val = ⊤ := by
    change f ⁻¹ᵁ W.val ⊓ f ⁻¹ᵁ U.val = ⊤
    rw [e,eU,inf_top_eq]
  have k : V.val ≤ W.val := inf_le_left
  exact (subchart γ τ c F f b (k.trans i) eV inf_le_right).mpr
    ((subchart γ τ c F f b (k.trans i) eV k).mp h)

private theorem top_of_point {X : Scheme.{0}} (s : Spec (CommRingCat.of L) ⟶ X)
    {U : X.Opens} {z : Spec (CommRingCat.of L)} (hz : s z ∈ U) : s ⁻¹ᵁ U = ⊤ := by
  apply top_unique
  intro w _
  rw [Subsingleton.elim w z]
  exact hz

variable (H : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (p : H.prestable.curve ⟶ F.prestable.curve) [IsAffineHom p] [FormallyUnramified p]
    (a : (Scheme.Modules.pullback p).obj (line F) ≅ line H)
    (s : Spec (CommRingCat.of L) ⟶ H.prestable.curve)
    (d : (Scheme.Modules.pullback s).obj (line H) ≅ N)

set_option maxHeartbeats 1800000 in
-- Change the ground or the total family with the genuine adjoint formula.
/-- Propagation of the pointwise comparison through a formally unramified step. -/
theorem identifies_comp (ha : PreservesDifferential F H p a)
    (h : Identifies γ τ c F (s ≫ p) (composite p a s d)) :
    Identifies γ τ c H s d := by
  let := separated H
  let z := IsLocalRing.closedPoint L
  let y := s z
  let W := A F (p y)
  let U := A H y
  let T : F.prestable.curve.affineOpens := ⟨W.originalOpen,W.originalOpen_isAffine⟩
  let J : H.prestable.curve.affineOpens := ⟨U.originalOpen ⊓ p ⁻¹ᵁ T.val,
    U.originalOpen_isAffine.inf (T.property.preimage p)⟩
  have eT : (s ≫ p) ⁻¹ᵁ T.val = ⊤ := top_of_point (s ≫ p) (z := z) W.originalOpen_mem
  have eJ : s ⁻¹ᵁ J.val = ⊤ := top_of_point s (z := z) ⟨U.originalOpen_mem,W.originalOpen_mem⟩
  have k : J.val ≤ p ⁻¹ᵁ T.val := inf_le_right
  have i : T.val ≤ (A F (p y)).originalOpen := le_rfl
  have j : J.val ≤ (A H y).originalOpen := inf_le_left
  apply identifies_of_chart γ τ c H s d J j eJ
  apply extend γ τ c H s d J j eJ _ (p.formallyUnramified_appLE T.property J.property k)
  intro r
  have hr := ConcreteCategory.congr_hom (point_comp p s k eT eJ T.property J.property) r
  have hv := value_comp τ p a s d k eT eJ (differential F T i r)
  refine (congrArg γ hr).trans ((h T i eT r).trans (congrArg (c * ·) (hv.trans ?_)))
  exact congrArg (value τ s d eJ) (ha T J (T.property.preimage p) i j k r)

omit [FormallyUnramified p] in
/-- Restrict the pointwise equality back to every original coordinate. -/
theorem identifies_before (ha : PreservesDifferential F H p a)
    (h : Identifies γ τ c H s d) :
    Identifies γ τ c F (s ≫ p) (composite p a s d) := by
  let := separated H
  let z := IsLocalRing.closedPoint L
  let y := s z
  let W := A F (p y)
  let U := A H y
  let T : F.prestable.curve.affineOpens := ⟨W.originalOpen,W.originalOpen_isAffine⟩
  let J : H.prestable.curve.affineOpens := ⟨U.originalOpen ⊓ p ⁻¹ᵁ T.val,
    U.originalOpen_isAffine.inf (T.property.preimage p)⟩
  have eT : (s ≫ p) ⁻¹ᵁ T.val = ⊤ := top_of_point (s ≫ p) (z := z) W.originalOpen_mem
  have eJ : s ⁻¹ᵁ J.val = ⊤ := top_of_point s (z := z) ⟨U.originalOpen_mem,W.originalOpen_mem⟩
  have k : J.val ≤ p ⁻¹ᵁ T.val := inf_le_right
  have i : T.val ≤ (A F (p y)).originalOpen := le_rfl
  have j : J.val ≤ (A H y).originalOpen := inf_le_left
  apply identifies_of_chart γ τ c F (s ≫ p) (composite p a s d) T i eT
  intro r
  have hr := ConcreteCategory.congr_hom (point_comp p s k eT eJ T.property J.property) r
  have hv := value_comp τ p a s d k eT eJ (differential F T i r)
  have he : value τ (s ≫ p) (composite p a s d) eT (differential F T i r) =
      value τ s d eJ (differential H J j (p.appLE T.val J.val k r)) :=
    hv.trans (congrArg (value τ s d eJ) (ha T J (T.property.preimage p) i j k r))
  exact (congrArg γ hr.symm).trans ((h J j eJ _).trans (congrArg (c * ·) he.symm))

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
