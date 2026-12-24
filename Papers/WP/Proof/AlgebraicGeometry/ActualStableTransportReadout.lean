import Papers.WP.Proof.AlgebraicGeometry.ActualStableFramedPowerReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoPullbackCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationLogarithmicPaths

/-! Pull a section comparison along the two actual paths to a field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
open WP.AlgebraicGeometry.MarkedCurves.ValuedLogarithmic
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {V K L : Type} [CommRing V] [CommRing K] [CommRing L] {g n : ℕ}
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of V))

local notation "frames" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection
local notation "U" => cartesianStableFamily F t
local notation "W" => cartesianStableFamily G t
local notation "Z" => Spec (CommRingCat.of L)

section Hom
variable {X Y : Scheme.{0}} {M : X.Modules} {D : Y.Modules} {ι κ : Type}
    (O : ι → X.Opens) (I : Atlas M O) (P : κ → Y.Opens) (H : Atlas D P)
    (qX : X ⟶ Spec (CommRingCat.of V)) (qY : Y ⟶ Spec (CommRingCat.of L))
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ D)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private theorem ground_square (k : V →+* L)
    (hf : f ≫ qX = qY ≫ Spec.map (CommRingCat.ofHom k)) :
    (actualRankOneSectionRing_groundPullbackToFrames O I P H qX qY f b hO hP).comp
        (algebraMap V (actualAffineSectionRing qX O (frameCoeff O I))) =
      (algebraMap L (actualAffineSectionRing qY P (frameCoeff P H))).comp k := by
  apply RingHom.ext
  exact actualRankOneSectionRing_groundPullbackToFrames_algebraMap O I P H qX qY f b hO hP k hf

end Hom

section Reading
variable {D : (Spec (CommRingCat.of L)).Modules} {ι : Type}
    (P : ι → (Spec (CommRingCat.of L)).Opens)
    (H : Atlas D P) (hP : iSup P = ⊤)

abbrev readings := actualAffineSectionRing (𝟙 (Z)) P (frameCoeff P H)

def read (s : Z ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line F) ≅ D) :
    ringOf F →+* readings P H :=
  actualRankOneSectionRing_groundPullbackToFrames (chart F) (frames F).frame P H p
    (𝟙 (Z)) s b (frames F).covers hP

theorem read_scalar (s : Z ⟶ F.prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line F) ≅ D)
    (k : V →+* L) (hs : s ≫ p = Spec.map (CommRingCat.ofHom k)) :
    (read F P H hP s b).comp (algebraMap V (ringOf F)) =
      (algebraMap L (readings P H)).comp k :=
  ground_square (chart F) (frames F).frame P H p (𝟙 (Z)) s b (frames F).covers hP k
    (hs.trans (Category.id_comp _).symm)

theorem read_pull (s : Z ⟶ (U).prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line U) ≅ D) :
    (read U P H hP s b).comp (pull F t) =
      read F P H hP (s ≫ pullback.fst p t)
        (((Scheme.Modules.pullbackComp s (pullback.fst p t)).app (line F)).symm ≪≫
          (Scheme.Modules.pullback s).mapIso
            (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t) ≪≫ b) :=
  actualRankOneSectionRing_groundPullbackToFrames_comp (chart F)
    (frames F).frame (chart U) (frames U).frame p (U).prestable.projection (pullback.fst p t)
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (frames F).covers (frames U).covers P H (𝟙 (Z)) s b hP

theorem read_forward (a : F ≅ G) (s : Z ⟶ G.prestable.curve)
    (b : (Scheme.Modules.pullback s).obj (line G) ≅ D) :
    (read G P H hP s b).comp (forward a) =
      read F P H hP (s ≫ a.inv.iso.hom)
        (((Scheme.Modules.pullbackComp s a.inv.iso.hom).app (line F)).symm ≪≫
          (Scheme.Modules.pullback s).mapIso
            (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
              (F := F) (H := G) a.inv) ≪≫ b) :=
  actualRankOneSectionRing_groundPullbackToFrames_comp (chart F)
    (frames F).frame (chart G) (frames G).frame p q a.inv.iso.hom
    (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := G) a.inv)
    (frames F).covers (frames G).covers P H (𝟙 (Z)) s b hP

end Reading

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
