import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothClassifyingChart

/-! Induction on the actual open configurations of smooth stable marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace FreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S T : Scheme.{0}} {g n : ℕ} (p : S ⟶ ground)
    (F : StableMarkedCurveFamily S g n) (q : T ⟶ ground)
    (G : StableMarkedCurveFamily T g (n + 1))

/-- Forgetting the last mark on any smooth family with at least three remaining
marks requires no change to the curve. -/
def dropLast (q : T ⟶ ground) (hn : 3 ≤ n)
    [SmoothOfRelativeDimension 1 G.prestable.projection] : StableMarkedCurveFamily T g n := by
  refine actualStableSelectedMarks Fin.castSuccEmb G ?_
  let i := Fin.castLEEmb hn
  let j := i.trans Fin.castSuccEmb
  have hs := actualSelectedThreeStable q j G (actualMarkedIrreducibleFibres_of_smooth q G)
  intro K hK hAlg y
  let h := pullback.snd G.prestable.projection y
  let u := fibreMarks (actualPrestableSelectedMarks Fin.castSuccEmb G) y
  let v := fibreMarks (actualPrestableSelectedMarks j G) y
  let r : MarkedFamilyIso h h u u → MarkedFamilyIso h h v v := fun a =>
    ⟨a.iso, a.hom_over, fun k => a.marks (i k)⟩
  let : Finite (MarkedFamilyIso h h v v) := hs K y
  exact Finite.of_injective r (fun _ _ he => MarkedFamilyIso.ext_iso (congrArg
    (fun z : MarkedFamilyIso h h v v => z.iso) he))

variable [SmoothOfRelativeDimension 1 F.prestable.projection]

local notation "f" => F.prestable.projection
local notation "h" => G.prestable.projection
local notation "u" => base F
local notation "r" => pullback.fst f u
local notation "v" => pullback.snd f u

private theorem preserves_new_marks {b : T ⟶ parameter F}
    {a : G.prestable.curve ⟶ F.prestable.curve}
    (hm : ∀ i : Fin n, G.prestable.marks i.castSucc ≫ a = (b ≫ u) ≫ F.prestable.marks i)
    (hl : G.prestable.marks (Fin.last n) ≫ a = b ≫ point F)
    {l : G.prestable.curve ⟶ pullback f u}
    (hl₁ : l ≫ r = a) (hl₂ : l ≫ v = h ≫ b) (i : Fin (n + 1)) :
    G.prestable.marks i ≫ l = b ≫ (family F).prestable.marks i := by
  apply pullback.hom_ext
  · rw [Category.assoc, hl₁, Category.assoc]
    cases i using Fin.lastCases
    · rw [hl, new_mark]
    · rw [hm, old_mark, Category.assoc]
  · rw [Category.assoc, hl₂, ← Category.assoc, G.prestable.section_eq, Category.id_comp,
      Category.assoc]
    have he : (family F).prestable.marks i ≫ v = 𝟙 _ := (family F).prestable.section_eq i
    rw [he, Category.comp_id]

set_option maxHeartbeats 900000 in
-- The same comparison is factored through the two projections of the actual pullback.
/-- A smooth classifying family remains classifying after adjoining one ordered mark. -/
theorem classifies_family (hn : 3 ≤ n) (hc : ClassifiesSmooth p F) :
    ClassifiesSmooth (base F ≫ p) (family F) := by
  intro T q G hG
  let H := dropLast G q hn
  have hs : SmoothOfRelativeDimension 1 H.prestable.projection := hG
  obtain ⟨⟨b, a⟩, ⟨hb, ha, hm⟩, unique⟩ := hc q H hs
  change b ≫ p = q at hb
  change IsPullback a G.prestable.projection f b at ha
  change ∀ i : Fin n, G.prestable.marks i.castSucc ≫ a = b ≫ F.prestable.marks i at hm
  let z := G.prestable.marks (Fin.last n)
  have hz : Set.range (z ≫ a) ⊆ Set.range (point F) := by
    rintro _ ⟨x, rfl⟩
    apply (mem_point_range F _).mpr
    intro i hi
    have hx : z x ∈ Set.range (H.prestable.marks i) := by
      rw [preimage_marks (G := H) (F := F) ha hm]
      exact hi
    exact (Set.disjoint_left.mp (G.prestable.disjoint (Fin.castSucc_ne_last i)))
      hx (Set.mem_range_self _)
  let k := IsOpenImmersion.lift (point F) (z ≫ a) hz
  have hk : k ≫ point F = z ≫ a := IsOpenImmersion.lift_fac _ _ _
  have hkb : k ≫ u = b := by
    have hzg : z ≫ G.prestable.projection = 𝟙 _ := G.prestable.section_eq _
    rw [base, ← Category.assoc, hk, Category.assoc, ha.w, ← Category.assoc, hzg, Category.id_comp]
  have hw : a ≫ f = (G.prestable.projection ≫ k) ≫ u := by
    rw [ha.w, Category.assoc, hkb]
  let l := pullback.lift a (G.prestable.projection ≫ k) hw
  have hl₁ : l ≫ r = a := pullback.lift_fst _ _ _
  have hl₂ : l ≫ v = G.prestable.projection ≫ k := pullback.lift_snd _ _ _
  have hc' : IsPullback (l ≫ r) G.prestable.projection f (k ≫ u) := by
    rw [hl₁, hkb]
    exact ha
  refine ⟨⟨k, l⟩, ⟨?_, hc'.of_right hl₂ (IsPullback.of_hasPullback f u),
    preserves_new_marks F G (b := k) (a := a) (by rw [hkb]; exact hm) hk.symm hl₁ hl₂⟩, ?_⟩
  · change k ≫ u ≫ p = q
    rw [← Category.assoc, hkb, hb]
  rintro ⟨w, c⟩ ⟨hwq, hcw, hmc⟩
  change w ≫ u ≫ p = q at hwq
  change IsPullback c G.prestable.projection v w at hcw
  change ∀ i, G.prestable.marks i ≫ c = w ≫ (family F).prestable.marks i at hmc
  have hpair : (w ≫ u, c ≫ r) = (b, a) := by
    apply unique
    refine ⟨(Category.assoc _ _ _).trans hwq,
      hcw.paste_horiz (IsPullback.of_hasPullback f u), ?_⟩
    intro i
    change G.prestable.marks i.castSucc ≫ c ≫ r = (w ≫ u) ≫ F.prestable.marks i
    rw [← Category.assoc, hmc, Category.assoc, old_mark, Category.assoc w u]
  have hca : c ≫ r = a := congrArg Prod.snd hpair
  have hwk : w = k := by
    apply (cancel_mono (point F)).mp
    rw [hk, ← hca, ← Category.assoc]
    change w ≫ point F = (G.prestable.marks (Fin.last n) ≫ c) ≫ r
    rw [hmc, Category.assoc, new_mark]
  apply Prod.ext
  · exact hwk
  · change c = l
    exact pullback.hom_ext (hca.trans hl₁.symm)
      (hcw.w.trans ((congrArg (fun x => G.prestable.projection ≫ x) hwk).trans hl₂.symm))

/-- Every stable number of ordered markings in genus zero has a single smooth
classifying family over a complex scheme, obtained by adjoining one section at a time. -/
theorem exists_genusZero_classifyingFamily (hn : 3 ≤ n) :
    ∃ (B : Scheme.{0}) (b : B ⟶ ground) (A : StableMarkedCurveFamily B 0 n),
      SmoothOfRelativeDimension 1 A.prestable.projection ∧ ClassifiesSmooth b A := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨_, 𝟙 ground, actualStableTrinionChart,
      actualStableTrinionFamily_smoothOfRelativeDimensionOne (𝟙 ground)
        actualStableTrinionChart,
      trinion_classifies⟩
  | succ m hm ih =>
    obtain ⟨B, b, A, hA, hcA⟩ := ih
    exact ⟨_, base A ≫ b, family A, family_smooth A, classifies_family b A hm hcA⟩

end FreshMark

end WP.AlgebraicGeometry.MarkedCurves
