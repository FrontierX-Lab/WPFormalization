import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedChartChange
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationJetReadout

/-! Detect the kernel of the jet map over an injective extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Prestable
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ArbitraryLogarithmic WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained.Valuation

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Chart

open Coefficients WP.AlgebraicGeometry.CurveGenus

private def Reads {R S A B C D : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] [AddCommGroup C] [AddCommGroup D] [Module R C] [Module S D]
    (u : A →+* B) (m : A →ₗ[R] C) (n : B →ₗ[S] D) (a : A) : Prop :=
  n (u a) = 0 ↔ m a = 0

section Aux


variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    {ι κ : Type} (O : ι → X.Opens) (F : Frames M O)
    (f : Y ⟶ X) (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (T : κ → Y.Opens) (H : Frames N T)
    (hO : iSup O = ⊤) (hT : iSup T = ⊤)
    {i : ι} {j : κ} {U : X.Opens} {V : Y.Opens}
    (hi : U ≤ O i) (k : V ≤ f ⁻¹ᵁ U) (hj : V ≤ T j)

private theorem detect_ring {R S : Type} [CommRing R] [CommRing S]
    (p : X ⟶ pt R) (q : Y ⟶ pt S) (t : Γ(X,U)) (v : Γ(Y,V))
    (hv : IsLeftRegular v)
    (e : ∃ u : Γ(Y,V)ˣ, f.appLE U V k t = v * u)
    (h : ∀ a, v ∣ f.appLE U V k a → t ∣ a)
    (d : ℕ) (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d) :
    letI := (affineGroundConstants p U).hom.toAlgebra
    letI := (affineGroundConstants q V).hom.toAlgebra
    Reads (actualRankOneSectionRing_groundPullbackToFrames O F T H p q f b hO hT)
      (jet O F p hi t d) (jet T H q hj v d) x :=
  detect_jet O F f b T H hO hT hi k hj p q t v hv e h d x hx

end Aux

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T] {g n : ℕ}
    {F : StableMarkedCurveFamily (pt R) g (n + 1)}
    {k : Fin (n + 1)} (c : Chart F k)

local notation "t" => Spec.map (CommRingCat.ofHom (algebraMap R T))
local notation "G" => cartesianStableFamily F t
local notation "f" => pullback.fst (PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable F)) t
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase

private theorem reads_after (b : Chart G k) (hb : b.U.val ≤ f ⁻¹ᵁ c.U.val)
    (hi : Function.Injective (algebraMap R T))
    (d : ℕ) (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d) :
    letI := c.algebra
    letI := b.algebra
    Reads (pull F t) (c.readJet d) (b.readJet d) x := by
  have h := evaluation_divides f (sectionAt F k) (sectionAt G k)
    (actualStableMarkedSection_baseChange_isPullback F t k).w hi
    c.U c.contains b.U hb b.contains c.t b.t c.equation b.equation
  exact detect_ring (X := F.prestable.curve) (Y := (G).prestable.curve)
    (M := L F) (N := L G) (Fresh.coverOf F) (C F).frame f
    (actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase F t)
    (Fresh.coverOf G) (C G).frame (C F).covers (C G).covers c.hj hb b.hj
    F.prestable.projection (G).prestable.projection c.t b.t b.regular
    (c.after_parameter t b hb) h d x hx

theorem after_iff (b : Chart G k) (hb : b.U.val ≤ f ⁻¹ᵁ c.U.val)
    (hi : Function.Injective (algebraMap R T))
    (d : ℕ) (x : ringOf F) (hx : x ∈ actualStablePowerPiece F d) :
    b.readJet d (pull F t x) = 0 ↔ c.readJet d x = 0 :=
  c.reads_after b hb hi d x hx

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
