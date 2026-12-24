import Papers.WP.Proof.AlgebraicGeometry.ActualTargetLogarithmicValuation
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationAtlasBaseDifferential
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLogarithmicInclusionNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicPaths

/-! Genuine sections of the logarithmic line: the differential of an
original coordinate, including arbitrary scalar and marked comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic

local notation "M" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualValuationCanonicalFrame
local notation "logLine" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "lineOver" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase

variable {R S : Type} [CommRing R] [CommRing S] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (H : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private theorem separated : F.prestable.curve.IsSeparated := by
  let := F.prestable.proper
  refine ⟨?_⟩
  rw [← terminal.comp_from F.prestable.projection]
  infer_instance

private abbrev inc := actualStableMarkedLogarithmicTwist_inclusion F (M F)

/-- The image of the canonical differential inside the logarithmic line. -/
def differential {x : F.prestable.curve} (W : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (a : Γ(F.prestable.curve,W.val)) :
    Γ(logLine F,W.val) :=
  letI := separated F
  (inc F).app W.val (actualValuationAtlasDerivative (A F) W.property i a)

private theorem restrictImage {X : Scheme.{0}} {P Q : X.Modules} (g : P ⟶ Q)
    {W V : X.Opens} (k : V ≤ W) (r : Γ(P,W)) (s : Γ(P,V))
    (e : P.presheaf.map (homOfLE k).op r = s) :
    Q.presheaf.map (homOfLE k).op (g.app W r) = g.app V s :=
  (ConcreteCategory.congr_hom (g.val.naturality (homOfLE k).op) r).symm.trans
    (congrArg (g.app V) e)

set_option maxHeartbeats 1300000 in
-- Restrict the canonical differential before applying the logarithmic inclusion.
theorem differential_restrict {x z : F.prestable.curve} (W U : F.prestable.curve.affineOpens)
    (i : W.val ≤ (A F x).originalOpen) (j : U.val ≤ (A F z).originalOpen)
    (k : U.val ≤ W.val) (a : Γ(F.prestable.curve,W.val)) :
    (logLine F).presheaf.map (homOfLE k).op (differential F W i a) =
      differential F U j (F.prestable.curve.presheaf.map (homOfLE k).op a) := by
  let := separated F
  let v := actualValuationAtlasDerivative (A F) W.property i a
  let w := actualValuationAtlasDerivative (A F) U.property j
    (F.prestable.curve.presheaf.map (homOfLE k).op a)
  refine restrictImage (inc F) k v w ?_
  exact (actualValuationAtlasDerivative_restrict (A F) W.property U.property k i a).trans
    (actualValuationAtlasDerivative_compare (A F) U.property (k.trans i) j _)

/-- Adjoint differential formula, with an arbitrary smaller affine open
in the source chart. -/
def PreservesDifferential (f : H.prestable.curve ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback f).obj (logLine F) ≅ logLine H) : Prop :=
  ∀ {y : H.prestable.curve} (W : F.prestable.curve.affineOpens)
    (U : H.prestable.curve.affineOpens) (_ : IsAffineOpen (f ⁻¹ᵁ W.val))
    (i : W.val ≤ (A F (f y)).originalOpen) (j : U.val ≤ (A H y).originalOpen)
    (k : U.val ≤ f ⁻¹ᵁ W.val) (a : Γ(F.prestable.curve,W.val)),
    (logLine H).presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom).val.app
        (op W.val) (differential F W i a)) =
      differential H U j (f.appLE W.val U.val k a)

private theorem includeAdjoint {X Y : Scheme.{0}} (f : Y ⟶ X)
    {P Q : X.Modules} {B C : Y.Modules} (i : P ⟶ Q) (j : B ⟶ C)
    (b : (Scheme.Modules.pullback f).obj P ≅ B)
    (c : (Scheme.Modules.pullback f).obj Q ≅ C)
    (h : (Scheme.Modules.pullback f).map i ≫ c.hom = b.hom ≫ j)
    {W : X.Opens} {U : Y.Opens} (k : U ≤ f ⁻¹ᵁ W)
    (v : Γ(P,W)) (u : Γ(B,U))
    (hd : B.presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) b.hom).val.app (op W) v)
        = u) :
    C.presheaf.map (homOfLE k).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) c.hom).val.app (op W)
        (i.app W v)) = j.app U u := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have hh := congrArg (adj.homEquiv P C) h
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right] at hh
  let w : Γ(B,f ⁻¹ᵁ W) := (adj.homEquiv _ _ b.hom).val.app (op W) v
  have e : (adj.homEquiv _ _ c.hom).val.app (op W) (i.app W v) = j.app (f ⁻¹ᵁ W) w :=
    congrArg (fun z => z.app W v) hh
  rw [e,← hd]
  exact (ConcreteCategory.congr_hom (j.val.naturality (homOfLE k).op) w).symm

section Ground

variable (S : Type) [CommRing S] [Algebra R S]
local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private def scalarAtlas :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection t)).obj (M F) ≅
      M (cartesianStableFamily F t) := by
  let := separated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (A F) (A (cartesianStableFamily F t))

private theorem scalarAtlas_eq :
    actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase F t = scalarAtlas F S := by
  have hA : actualAffineMapAlgebra t = ‹Algebra R S› := by
    unfold actualAffineMapAlgebra
    rw [Spec.preimage_map]
    exact toAlgebra_algebraMap
  have h (B C : Algebra R S) (he : B = C) :
      HEq (letI := B; scalarAtlas F S) (letI := C; scalarAtlas F S) := by
    cases he
    rfl
  unfold actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase
  rw [eq_mpr_eq_cast]
  exact eq_of_heq ((cast_heq _ _).trans (h _ _ hA))

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2200000 in
-- Apply the canonical transport before inserting the actual marking ideal.
/-- Differential compatibility for the scalar comparison of arbitrary affine bases. -/
theorem preserves_baseChange :
    PreservesDifferential F (cartesianStableFamily F t)
      (pullback.fst F.prestable.projection t) (lineOver F t) := by
  intro y W U hV i j k a
  let := separated F
  let G := cartesianStableFamily F t
  let := separated G
  refine includeAdjoint _ (inc F) (inc G) _ _ (actualMarkedLogarithmicInclusion_baseChange F t)
    k (actualValuationAtlasDerivative (A F) W.property i a)
    (actualValuationAtlasDerivative (A G) U.property j
      ((pullback.fst F.prestable.projection t).appLE W.val U.val k a)) ?_
  rw [scalarAtlas_eq]
  exact actualValuationAtlasDerivative_baseChange (S := S) (A F) (A G)
    W.property hV U.property i j k a

end Ground

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1600000 in
-- The marked transport has the same underlying adjunction and the original inclusion.
/-- Differential compatibility for isomorphisms of actual marked families. -/
theorem preserves_familyIso (G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (a : MarkedFamilyIso G.prestable.projection F.prestable.projection
      G.prestable.marks F.prestable.marks) :
    PreservesDifferential F G a.iso.hom
      (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a) := by
  intro y W U hV i j k r
  let := separated F
  let := separated G
  refine includeAdjoint _ (inc F) (inc G) _ _
    (actualMarkedLogarithmicInclusion_familyIso (F := F) (H := G) a)
    k (actualValuationAtlasDerivative (A F) W.property i r)
    (actualValuationAtlasDerivative (A G) U.property j (a.iso.hom.appLE W.val U.val k r)) ?_
  exact actualValuationAtlasDerivative_familyIso (A F) a.iso a.hom_over (A G)
    W.property hV U.property i j k r

end WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
