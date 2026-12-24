import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWitness
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedDualCoordinates

/-! A vertical first jet lifts every point outside the contracted tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Projection

open Fibre Tail


open Jet (red base)
variable {S T W : Scheme.{0}}

theorem lift_fixed_jet {q : S ⟶ k} {r : T ⟶ k} {A : StableMarkedCurveFamily S g n}
    {B : StableMarkedCurveFamily T g n} (L : MarkedChartSpan q r A B W) (w : Jet.D ⟶ W)
    {b : k ⟶ T} (hb : w ≫ L.right = base ≫ b)
    (y : k ⟶ A.prestable.curve) (hy : y ≫ A.prestable.projection = (red ≫ w) ≫ L.left) :
    ∃ u : Jet.D ⟶ A.prestable.curve, red ≫ u = y ∧
      u ≫ A.prestable.projection = w ≫ L.left := by
  let a := L.leftCart.lift y (red ≫ w) hy
  have ha : a ≫ L.toLeft = y := L.leftCart.lift_fst _ _ _
  have hd : a ≫ L.projection = red ≫ w := L.leftCart.lift_snd _ _ _
  have h : (base ≫ a ≫ L.toRight) ≫ B.prestable.projection = w ≫ L.right := by
    rw [Category.assoc,Category.assoc,L.rightCart.w,← Category.assoc a,hd,Category.assoc,
      hb,← Category.assoc red,Jet.section_eq,Category.id_comp]
  let t := L.rightCart.lift (base ≫ a ≫ L.toRight) w h
  have ht : t ≫ L.toRight = base ≫ a ≫ L.toRight := L.rightCart.lift_fst _ _ _
  have he : t ≫ L.projection = w := L.rightCart.lift_snd _ _ _
  have ht' : red ≫ t = a := by
    apply L.rightCart.hom_ext
    · rw [Category.assoc,ht,← Category.assoc,Jet.section_eq,Category.id_comp]
    rw [Category.assoc,he,hd]
  exact ⟨t ≫ L.toLeft,by rw [← Category.assoc,ht',ha],
    by rw [Category.assoc,L.leftCart.w,← Category.assoc,he]⟩

theorem avoid_centre (q : T ⟶ S) [IsSeparated q] (s : S ⟶ T) (hs : s ≫ q = 𝟙 _)
    (y : k ⟶ T) (hn : y ≠ (y ≫ q) ≫ s) (u : k) : y u ∉ Set.range s := by
  rintro ⟨a,ha⟩
  obtain ⟨z,-,-⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback s y) a u ha
  let b := pullback.snd s y
  let _ : Surjective b := ⟨fun v => ⟨z,Subsingleton.elim _ v⟩⟩
  have he : pullback.fst s y ≫ s = b ≫ y := pullback.condition
  apply hn
  apply ext_of_isDominant_of_isSeparated q (by rw [Category.assoc,hs,Category.comp_id]) b
  rw [← Category.assoc,← Category.assoc,← he,
    Category.assoc (pullback.fst s y) s q,hs,Category.comp_id]

theorem pull_away {A : StableMarkedCurveFamily S g (n + 1)} (D : Drop A)
    [IsReduced D.old.prestable.curve] (h : D.AwayImage) (y : k ⟶ A.prestable.curve)
    (hn : y ≫ D.c ≠ (y ≫ A.prestable.projection) ≫ A.prestable.marks 0 ≫ D.c)
    (u : Jet.D ⟶ D.old.prestable.curve) (hu : red ≫ u = y ≫ D.c) :
    ∃ z : Jet.D ⟶ A.prestable.curve, red ≫ z = y ∧ z ≫ D.c = u := by
  let _ := D.old.prestable.proper
  let s := A.prestable.marks 0 ≫ D.c
  let q := D.old.prestable.projection
  have hs : s ≫ q = 𝟙 _ := by
    unfold s q
    rw [Category.assoc,D.over_base,A.prestable.section_eq]
  let _ : IsClosedImmersion s := by
    let _ : IsClosedImmersion (s ≫ q) := by rw [hs]; infer_instance
    exact IsClosedImmersion.of_comp s q
  let V : D.old.prestable.curve.Opens :=
    ⟨(Set.range s)ᶜ,s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : IsIso (D.c ∣_ V) := D.unchanged h V fun _ hy => hy
  have hv : ∀ w : k, D.c (y w) ∉ Set.range s := by
    refine avoid_centre q s hs (y ≫ D.c) ?_
    unfold q
    rw [Category.assoc y D.c D.old.prestable.projection,D.over_base]
    exact hn
  have he : Set.range u ⊆ Set.range V.ι := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := FourChart.dual_surjective (K := ℂ) a
    change (red ≫ u) b ∈ _
    rw [hu]
    exact ⟨⟨_,hv b⟩,rfl⟩
  let l := IsOpenImmersion.lift V.ι u he
  let z := l ≫ inv (D.c ∣_ V) ≫ (D.c ⁻¹ᵁ V).ι
  have hz : z ≫ D.c = u := by
    unfold z
    rw [Category.assoc,Category.assoc,← morphismRestrict_ι,IsIso.inv_hom_id_assoc]
    exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨z,?_,hz⟩
  symm
  apply (show Away D.c s from h) y (red ≫ z) _ hv
  rw [Category.assoc,hz,hu]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
