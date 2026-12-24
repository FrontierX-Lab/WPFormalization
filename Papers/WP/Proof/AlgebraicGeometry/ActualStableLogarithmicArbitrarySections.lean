import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryCoherence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFramedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundScalars

/-! Composition of pullbacks of the original all-degree ring on arbitrary affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ModuleHomSheaf.Pullback
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R S T K : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing K] {g n : ℕ}

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "line" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "lineOver" => actualStableCanonicalLogarithmicLine_baseChangeIso_arbitraryBase

private abbrev lineIso {F H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
      H.prestable.marks F.prestable.marks) :=
  actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase (F := F) (H := H) a

private abbrev U (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (i : Fin (C F).size) := ((C F).opens i).val

/-- All powers of the logarithmic line, using the finite affine frames of the given family. -/
abbrev ringOf (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :=
  actualStableLogarithmicSectionAlgebra_arbitraryBase F (C F)

private def leg (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (f : H.prestable.curve ⟶ F.prestable.curve)
    (m : (Scheme.Modules.pullback f).obj (line F) ≅ line H) : ringOf F →+* ringOf H :=
  actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame (U H) (C H).frame
    F.prestable.projection H.prestable.projection f m (C F).covers (C H).covers

set_option maxHeartbeats 1000000 in
-- Compare two paths carrying four different affine grounds independently.
private theorem legSquare
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (H : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (E : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)
    (p : H.prestable.curve ⟶ F.prestable.curve)
    (u : E.prestable.curve ⟶ H.prestable.curve)
    (v : D.prestable.curve ⟶ F.prestable.curve)
    (k : E.prestable.curve ⟶ D.prestable.curve)
    (ha : k ≫ v = u ≫ p)
    (b₁ : (Scheme.Modules.pullback p).obj (line F) ≅ line H)
    (b₂ : (Scheme.Modules.pullback u).obj (line H) ≅ line E)
    (b₀ : (Scheme.Modules.pullback v).obj (line F) ≅ line D)
    (c : (Scheme.Modules.pullback k).obj (line D) ≅ line E)
    (h : (inverseImagePathIso p u v k ha).app (line F) ≪≫
         (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂ =
       (Scheme.Modules.pullback k).mapIso b₀ ≪≫ c) :
    (leg H E u b₂).comp (leg F H p b₁) = (leg D E k c).comp (leg F D v b₀) := by
  let d₀ := (Scheme.Modules.pullbackComp u p).app (line F)
  let d₁ := (Scheme.Modules.pullbackComp k v).app (line F)
  let e := (Scheme.Modules.pullbackCongr ha).app (line F)
  change (d₁ ≪≫ e ≪≫ d₀.symm) ≪≫ (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂ = _ at h
  have he : e ≪≫ (d₀.symm ≪≫ (Scheme.Modules.pullback u).mapIso b₁ ≪≫ b₂) =
      d₁.symm ≪≫ (Scheme.Modules.pullback k).mapIso b₀ ≪≫ c := by
    simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc] using congrArg (d₁.symm ≪≫ ·) h
  have h₁ := actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame
    (U H) (C H).frame F.prestable.projection H.prestable.projection p b₁ (C F).covers
    (C H).covers (U E) (C E).frame E.prestable.projection u b₂ (C E).covers
  have h₂ := actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame
    (U D) (C D).frame F.prestable.projection D.prestable.projection v b₀ (C F).covers
    (C D).covers (U E) (C E).frame E.prestable.projection k c (C E).covers
  have h₃ := actualRankOneSectionRing_groundPullbackToFrames_congr (U F) (C F).frame
    (U E) (C E).frame F.prestable.projection E.prestable.projection (C F).covers (C E).covers
    (k ≫ v) (u ≫ p) ha _ _ he
  exact h₁.trans (h₃.symm.trans h₂.symm)

section Marked

variable {F H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

/-- Sections are transported in the forward direction by the inverse of a marked arrow. -/
def forward (e : F ≅ H) : ringOf F →+* ringOf H :=
  leg F H e.inv.iso.hom (lineIso (F := F) (H := H) e.inv)

/-- The actual equivalence acting on all the sections at once. -/
def marked (e : F ≅ H) : ringOf F ≃ₐ[R] ringOf H :=
  actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase (F := F) (H := H)
    e.inv (C F) (C H)

/-- The frame equivalence and direct section pullback are the same ring map. -/
theorem marked_map (e : F ≅ H) : (marked e).toRingEquiv.toRingHom = forward e := by
  exact actualRankOneSectionRing_groundIsoOfTotalIso_toRingHom
    (U F) (C F).frame (U H) (C H).frame F.prestable.projection e.inv.iso.hom
    (lineIso (F := F) (H := H) e.inv) (C F).covers (C H).covers
    H.prestable.projection e.inv.hom_over

/-- Forward transport respects the original structural morphism. -/
theorem forward_commutes (e : F ≅ H) (r : R) :
    forward e (algebraMap R (ringOf F) r) = algebraMap R (ringOf H) r := by
  rw [← marked_map]
  exact (marked e).commutes r

/-- The forward comparison is injective on the full section algebra. -/
theorem forward_injective (e : F ≅ H) : Function.Injective (forward e) := by
  rw [← marked_map]
  exact (marked e).injective

/-- On the actual section rings, two changes of a marked family compose. -/
theorem forward_comp (a : F ≅ H) (b : H ≅ J) :
    (forward b).comp (forward a) = forward (a ≪≫ b) := by
  let m₁ := lineIso (F := F) (H := H) a.inv
  let m₂ := lineIso (F := H) (H := J) b.inv
  let m₀ := lineIso (F := F) (H := J) (b.inv.trans a.inv)
  let α := (Scheme.Modules.pullbackComp b.inv.iso.hom a.inv.iso.hom).app (line F)
  have hm : α.symm ≪≫ (Scheme.Modules.pullback b.inv.iso.hom).mapIso m₁ ≪≫ m₂ = m₀ :=
    (congrArg (α.symm ≪≫ ·) (marked_comp (F := F) (H := H) (J := J) a.inv b.inv)).trans
      (Iso.symm_self_id_assoc _ _)
  have hRing := actualRankOneSectionRing_groundPullbackToFrames_comp (U F) (C F).frame
    (U H) (C H).frame F.prestable.projection H.prestable.projection a.inv.iso.hom
    m₁ (C F).covers (C H).covers (U J) (C J).frame J.prestable.projection b.inv.iso.hom
    m₂ (C J).covers
  exact hRing.trans (congrArg (leg F J (b.inv.iso.hom ≫ a.inv.iso.hom)) hm)

end Marked

section Scalar

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

/-- Pullback of all powers along an arbitrary affine change of base. -/
def pull (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    ringOf F →+* ringOf (cartesianStableFamily F f) :=
  leg F (cartesianStableFamily F f) (pullback.fst F.prestable.projection f) (lineOver F f)

/-- Pullback on scalars is the original affine algebra map. -/
theorem pull_algebraMap (k : R →+* S) (r : R) :
    let f := Spec.map (CommRingCat.ofHom k)
    pull F f (algebraMap R (ringOf F) r) =
      algebraMap S (ringOf (cartesianStableFamily F f)) (k r) := by
  intro f
  unfold pull leg
  apply actualRankOneSectionRing_groundPullbackToFrames_algebraMap
  exact pullback.condition

/-- Natural transport of sections on a marked Cartesian square. -/
theorem pull_forward {H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    (f : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (a : F ≅ H) :
    (pull H f).comp (forward a) =
      (forward ((cartesianStableFamilyFunctor f).mapIso a)).comp (pull F f) := by
  let a' := (cartesianStableFamilyFunctor f).map a.inv
  have ha := MarkedFamilyIso.cartesian_hom_fst a.inv f H.prestable.section_eq F.prestable.section_eq
  exact legSquare F H (cartesianStableFamily F f) (cartesianStableFamily H f)
    a.inv.iso.hom (pullback.fst H.prestable.projection f) (pullback.fst F.prestable.projection f)
    a'.iso.hom ha (lineIso (F := F) (H := H) a.inv) (lineOver H f) (lineOver F f)
    (lineIso (F := cartesianStableFamily F f) (H := cartesianStableFamily H f) a')
    (marked_scalar (F := F) (H := H) f a.inv a' ha)

variable [Algebra R S]
local notation "p₁" => Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- Scalar extension to the actual ring of a flat pullback family. -/
abbrev changeRing [Module.Flat R S] :=
  actualStableLogarithmicFlatSections (K := S) F (C F) (C (cartesianStableFamily F p₁))

/-- Evaluation of the flat comparison on original pure tensors. -/
theorem changeRing_tmul [Module.Flat R S] (s : S) (x : ringOf F) :
    changeRing F (s ⊗ₜ[R] x) = s • pull F p₁ x := by
  let : IsProper F.prestable.projection := F.prestable.proper
  unfold changeRing actualStableLogarithmicFlatSections pull leg
  apply actualRankOneSectionRing_flatBaseChangeIntoFrames_tmul_groundPullback

variable [Algebra S T] [Algebra R T] [IsScalarTower R S T]

local notation "p₂" => Spec.map (CommRingCat.ofHom (algebraMap S T))
local notation "p₀" => Spec.map (CommRingCat.ofHom (algebraMap R T))

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1450000 in
-- Compose the actual three scalar maps using the direct-to-iterated marked isomorphism.
/-- Sections on successive scalar extensions agree via the original marked associator. -/
theorem pull_comp (hc : p₂ ≫ p₁ = p₀) :
    (pull (cartesianStableFamily F p₁) p₂).comp (pull F p₁) =
      (forward (cartesianStableFamilyDirectToIterated F p₁ p₂ p₀ hc)).comp (pull F p₀) := by
  let H := cartesianStableFamily F p₁
  let D := cartesianStableFamily F p₀
  let E := cartesianStableFamily H p₂
  let q := F.prestable.projection
  let a := actualMarkedScalarPullbackCompIso (S := S) (T := T) q F.prestable.marks
    F.prestable.section_eq
  have ha : a.iso.hom ≫ pullback.fst q p₀ =
      pullback.fst H.prestable.projection p₂ ≫ pullback.fst q p₁ :=
    actualAffineScalarPullbackCompIso_fst (S := S) (T := T) q
  unfold forward
  rw [cartesianStableFamilyDirectToIterated_inv_eq_scalarPullbackCompIso]
  exact legSquare F H D E (pullback.fst q p₁) (pullback.fst H.prestable.projection p₂)
    (pullback.fst q p₀) a.iso.hom ha (lineOver F p₁) (lineOver H p₂) (lineOver F p₀)
    (lineIso (F := D) (H := E) a) (scalar_comp F S T)

end Scalar

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
