import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopReplacement

/-! The two chosen sections of a field curve are pinched in an honest scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)

structure Pinch (q : X ⟶ pt K) (a b : pt K ⟶ X) where
  Y : Scheme.{0}
  d : Y ⟶ pt K
  m : X ⟶ Y
  over_base : m ≫ d = q
  ring : CommRingCat.{0}
  [alg : Algebra K ring]
  [ft : Algebra.FiniteType K ring]
  [sm : SmoothOfRelativeDimension 1 (Spec.algebraMap K ring)]
  f : ring →ₐ[K] K
  l : ring →ₐ[K] K
  ne : f ≠ l
  u : Spec ring ⟶ X
  j : pt (f.equalizer l) ⟶ Y
  [hu : IsOpenImmersion u]
  [hj : IsOpenImmersion j]
  a_eq : point f ≫ u = a
  b_eq : point l ≫ u = b
  hq : u ≫ q = Spec.algebraMap K ring
  hd : j ≫ d = Spec.algebraMap K (f.equalizer l)
  local_map : IsPullback u (Spec.algebraMap (f.equalizer l) ring) m j
  V : X.Opens
  w : V.toScheme ⟶ Y
  [hw : IsOpenImmersion w]
  complement : ∀ x : X, x ∈ V ↔
    x ≠ a (IsLocalRing.closedPoint K) ∧ x ≠ b (IsLocalRing.closedPoint K)
  local_id : IsPullback V.ι (𝟙 _) m w
  covers : Set.range j ∪ Set.range w = Set.univ

attribute [instance] Pinch.alg Pinch.ft Pinch.sm Pinch.hu Pinch.hj Pinch.hw

theorem exists_pinch [IsAlgClosed K] (F : StableMarkedCurveFamily (pt K) g n)
    {i t : Fin n} (hit : i ≠ t) :
    Nonempty (Pinch F.prestable.projection (F.prestable.marks i) (F.prestable.marks t)) := by
  obtain ⟨A,cA,aA,u,f,l,hft,hsm,hu,hq,ha,hb,hne⟩ := coordinates F hit
  let D := f.equalizer l
  let p := Spec.algebraMap D A
  let J := p ⁻¹ᵁ away f l
  let a := F.prestable.marks i
  let b := F.prestable.marks t
  let V : F.prestable.curve.Opens := ⟨({a o} ∪ {b o} : Set F.prestable.curve)ᶜ,
    ((closed F i).union (closed F t)).isOpen_compl⟩
  have hv (x : F.prestable.curve) : x ∈ V ↔ x ≠ a o ∧ x ≠ b o := not_or
  have he : u ⁻¹ᵁ V = J := by
    ext x
    change u x ∈ V ↔ p x ∈ away f l
    rw [hv,mem_away]
    unfold a b
    rw [← ha,← hb,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    simp only [Ne,u.isOpenEmbedding.injective.eq_iff]
  have hc : Set.range u ∪ Set.range V.ι = Set.univ := by
    rw [Scheme.Opens.range_ι]
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ V
    · exact Or.inr hx
    left
    rw [hv] at hx
    push Not at hx
    by_cases ht : x = a o
    · rw [ht,show a = _ from ha.symm,Scheme.Hom.comp_apply]
      exact Set.mem_range_self _
    rw [hx ht,show b = _ from hb.symm,Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  let r := u.resLE V J he.ge
  have H : IsPullback J.ι r u V.ι := by
    apply IsPullback.flip
    apply IsOpenImmersion.isPullback _ _ _ _ (Scheme.Hom.resLE_comp_ι _ _).symm
    rw [Scheme.Opens.opensRange_ι,Scheme.Opens.opensRange_ι,he]
  let _ : IsOpenImmersion r := MorphismProperty.of_isPullback H inferInstance
  let _ := away_open f l
  have hp : p ⁻¹ᵁ (J.ι ≫ p).opensRange = J := by
    rw [show (J.ι ≫ p).opensRange = away f l from Opens.ext (away_range f l)]
  have hs : u ≫ F.prestable.projection = p ≫ Spec.algebraMap K D := by
    rw [hq]
    unfold p Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  obtain ⟨Y,d,m,j,w,hj,hw,ho,hd,hm,h₁,h₂⟩ := replace_chart H hc p
    (by rw [Scheme.Opens.opensRange_ι]; exact hp) _ _ hs
  exact ⟨{ Y := Y
           d := d
           m := m
           over_base := hm
           ring := CommRingCat.of A
           alg := aA
           ft := hft
           sm := hsm
           f := f
           l := l
           ne := hne
           u := u
           j := j
           hu := hu
           hj := hj
           a_eq := ha
           b_eq := hb
           hq := hq
           hd := hd
           local_map := h₁
           V := V
           w := w
           hw := hw
           complement := hv
           local_id := h₂
           covers := ho }⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
