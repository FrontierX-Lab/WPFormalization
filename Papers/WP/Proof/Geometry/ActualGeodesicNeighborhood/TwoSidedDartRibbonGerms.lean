import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonEdgeNeighborhood

/-! Independent local charts for the two original signed edge strips
provide separation and cover an ambient neighborhood at every width. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology

namespace WP.V5.Stage1.GeodesicNeighborhood

/-- The second coordinate has the sign specified by the side. -/
def signedDartSide (right : Bool) (r : ℝ) : Prop :=
  if right then 0 < r else r < 0

/-- A pair of independently patched local rail charts gives exact
signed fiber separation and covers a neighborhood whenever the source
coordinates are cut down around the original zero point. -/
theorem exists_two_sided_dart_ribbon_germ
    (F : Bool → ℝ × ℝ → ℝ × ℝ) (s : ℝ)
    (hFloor : ∀ b, ∀ᶠ t in 𝓝 s, F b (t,0) = (t,0))
    (hChart : ∀ b, ∃ (E : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
      (D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)),
      (s,0) ∈ E.source ∧ (E : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (s,(0 : ℝ))] F b ∧
      HasStrictFDerivAt (F b) D (s,0) ∧ 0 < (D (0,1)).2) :
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧ (s,0) ∈ S ∧
      (∀ b p, p ∈ S → signedDartSide b p.2 → signedDartSide b (F b p).2) ∧
      (∀ b c p q, p ∈ S → q ∈ S → signedDartSide b p.2 → signedDartSide c q.2 →
        F b p = F c q → b = c ∧ p = q) ∧
      ∀ W : Set (ℝ × ℝ), IsOpen W → (s,0) ∈ W →
        ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (s,0) ∈ V ∧
          V ⊆ F true '' (S ∩ W ∩ {p | 0 ≤ p.2}) ∪ F false '' (S ∩ W ∩ {p | p.2 ≤ 0}) := by
  choose E D hES hEq hD hP using hChart
  have hOne (b : Bool) : ∃ A : Set (ℝ × ℝ), IsOpen A ∧ (s,0) ∈ A ∧
      A ⊆ (E b).source ∧ (∀ q ∈ A, E b q = F b q) ∧
      ∀ q ∈ A, (0 ≤ (F b q).2 ↔ 0 ≤ q.2) ∧ ((F b q).2 ≤ 0 ↔ q.2 ≤ 0) := by
    obtain ⟨W,hW,hw,hsW⟩ := mem_nhds_iff.mp (hEq b)
    obtain ⟨U,hU,hsU,hSign⟩ := exists_ribbon_rail_preserves_transverse_sign
      (F b) s (D b) (hD b) (hP b) (hFloor b)
    refine ⟨(W ∩ U) ∩ (E b).source,(hw.inter hU).inter (E b).open_source,
      ⟨⟨hsW,hsU⟩,hES b⟩,fun _ h => h.2,fun q h => hW h.1.1,fun q h => hSign q h.1.2⟩
  choose A hA hsA hSource hFormula hSign using hOne
  let S := A true ∩ A false
  have hS : IsOpen S := (hA true).inter (hA false)
  have hsS : (s,0) ∈ S := ⟨hsA true,hsA false⟩
  have hSA (b : Bool) : S ⊆ A b := by
    cases b
    · exact fun _ h => h.2
    · exact fun _ h => h.1
  have hStrict (b : Bool) (p : ℝ × ℝ) (hp : p ∈ S) (h : signedDartSide b p.2) :
      signedDartSide b (F b p).2 := by
    obtain ⟨hL,hR⟩ := hSign b p (hSA b hp)
    cases b
    · exact lt_of_not_ge fun h' => (not_le.mpr h) (hL.mp h')
    · exact lt_of_not_ge fun h' => (not_le.mpr h) (hR.mp h')
  refine ⟨S,hS,hsS,hStrict,?_,?_⟩
  · intro b c p q hp hq hpb hqc he
    have hB : b = c := by
      have hf := hStrict b p hp hpb
      have hg := hStrict c q hq hqc
      rw [he] at hf
      cases b <;> cases c
      · rfl
      · exact (lt_asymm hf hg).elim
      · exact (lt_asymm hf hg).elim
      · rfl
    subst c
    have he' : E b p = E b q :=
      (hFormula b p (hSA b hp)).trans (he.trans (hFormula b q (hSA b hq)).symm)
    exact ⟨rfl,(E b).injOn (hSource b (hSA b hp)) (hSource b (hSA b hq)) he'⟩
  · intro W hW hsW
    let T := S ∩ W
    have hT : IsOpen T := hS.inter hW
    have hsT : (s,0) ∈ T := ⟨hsS,hsW⟩
    have hTS (b : Bool) : T ⊆ (E b).source := fun _ h => hSource b (hSA b h.1)
    have hO (b : Bool) : IsOpen (E b '' T) := (E b).isOpen_image_of_subset_source hT (hTS b)
    have hZ (b : Bool) : E b (s,0) = (s,0) := by
      have hp : F b (s,0) = (s,0) := (hFloor b).self_of_nhds
      exact (hFormula b (s,0) (hsA b)).trans hp
    let V := (E true '' T) ∩ (E false '' T)
    refine ⟨V,(hO true).inter (hO false),⟨⟨(s,0),hsT,hZ true⟩,⟨(s,0),hsT,hZ false⟩⟩,?_⟩
    intro q hq
    rcases le_total 0 q.2 with hq' | hq'
    · obtain ⟨p,hp,hpEq⟩ := hq.1
      have he : F true p = q := (hFormula true p (hSA true hp.1)).symm.trans hpEq
      exact Or.inl ⟨p,⟨hp,((hSign true p (hSA true hp.1)).1).mp (he ▸ hq')⟩,he⟩
    · obtain ⟨p,hp,hpEq⟩ := hq.2
      have he : F false p = q := (hFormula false p (hSA false hp.1)).symm.trans hpEq
      exact Or.inr ⟨p,⟨hp,((hSign false p (hSA false hp.1)).2).mp (he ▸ hq')⟩,he⟩

end WP.V5.Stage1.GeodesicNeighborhood
