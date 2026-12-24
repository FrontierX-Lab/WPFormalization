import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberCover

/-! An equivariant map is determined by the map on the closed physical
chamber. The old triangulation may refine that chamber arbitrarily. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.Common WP.V5.CuspOpening SideDevelopment

/-- A locally finite closed cover subordinate to the translates of
one chamber, with the actual deck words witnessing the inclusions. -/
structure OpeningChamberAtlas {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) where
  Index : Type
  cell : Index → Set ℍ
  covers : (⋃ i, cell i) = univ
  finite : LocallyFinite cell
  closed : ∀ i, IsClosed (cell i)
  word : Index → FreeGroup (OpeningFoldIndex t)
  placed : ∀ i, cell i ⊆ (fun z : ℍ => openingFoldHom D d (word i) • z) ''
    openingPhysicalChamber D d

/-- A side pairing moves the closed chamber into the closed opposite
region. This also applies at the original cusp parameter zero. -/
theorem opening_pairing_closure {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (p : OpeningFoldIndex t × Bool) {z : ℍ} (hz : z ∈ openingPhysicalChamber D d) :
    openingFoldLetter D d p • z ∈ closure (openingFoldExterior D d p.1 p.2) := by
  by_contra hNo
  have he := (opening_fold_exterior_pairing_mem_complement D d p.1 p.2
    (openingFoldLetter D d p • z)).mpr hNo
  rw [opening_fold_letter_opposite_inverse,inv_smul_smul] at he
  exact ((mem_openingPhysicalChamber_iff D d z).mp hz p.1 (!p.2)) he

variable {t : FiniteTree} {D : DevelopingAtlas (.inl t)} {d e : ℝ}

private theorem reduced_chamber_crossing
    (hdis : Pairwise fun i j : OpeningFoldIndex t × Bool =>
      Disjoint (closure (openingFoldExterior D d i.1 i.2))
        (closure (openingFoldExterior D d j.1 j.2)))
    (p : OpeningFoldIndex t × Bool) (w : List (OpeningFoldIndex t × Bool))
    (hReduced : FreeGroup.IsReduced (p::w)) {z : ℍ} (hz : z ∈ openingPhysicalChamber D d) :
    let u := openingFoldWord D d (p::w) • z
    u ∈ closure (openingFoldExterior D d p.1 p.2) ∧
      (w ≠ [] → u ∈ openingFoldExterior D d p.1 p.2) := by
  induction w generalizing p with
  | nil =>
    change _ ∧ _
    simp only [openingFoldWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact ⟨opening_pairing_closure D d p hz,fun h => (h rfl).elim⟩
  | cons q w ih =>
    obtain ⟨hPQ,hTail⟩ := FreeGroup.isReduced_cons_cons.mp hReduced
    let u := openingFoldWord D d (q::w) • z
    have hu := (ih q hTail).1
    have hNe : q ≠ (p.1,!p.2) := by
      intro hEq
      have hSame : p.1 = q.1 := (congrArg Prod.fst hEq).symm
      have hs := (hPQ hSame).trans (congrArg Prod.snd hEq)
      cases hp : p.2 <;> simp [hp] at hs
    have hU : u ∉ closure (openingFoldExterior D d p.1 (!p.2)) :=
      disjoint_left.mp (hdis hNe) hu
    have hMove := (opening_fold_exterior_pairing_mem_complement D d p.1 (!p.2) u).mpr hU
    rw [Bool.not_not] at hMove
    have hWord : openingFoldWord D d (p::q::w) • z ∈ openingFoldExterior D d p.1 p.2 := by
      change (openingFoldLetter D d p * openingFoldWord D d (q::w)) • z ∈ _
      rw [mul_smul]
      exact hMove
    exact ⟨subset_closure hWord,fun _ => hWord⟩

private theorem paired_chamber_word
    (hdis : Pairwise fun i j : OpeningFoldIndex t × Bool =>
      Disjoint (closure (openingFoldExterior D d i.1 i.2))
        (closure (openingFoldExterior D d j.1 j.2)))
    (S : ℍ ≃ₜ ℍ)
    (hSide : ∀ v z, z ∈ openingPhysicalChamber D d →
      openingFoldGenerator D d v • z ∈ openingPhysicalChamber D d →
      S (openingFoldGenerator D d v • z) = openingFoldGenerator D e v • S z)
    (a : FreeGroup (OpeningFoldIndex t)) (z : ℍ) (hz : z ∈ openingPhysicalChamber D d)
    (hw : openingFoldHom D d a • z ∈ openingPhysicalChamber D d) :
    S (openingFoldHom D d a • z) = openingFoldHom D e a • S z := by
  rw [openingFoldHom_toWord] at hw
  rw [openingFoldHom_toWord,openingFoldHom_toWord]
  have hRed := FreeGroup.isReduced_toWord (x := a)
  cases he : a.toWord with
  | nil => simp [openingFoldWord]
  | cons p tail =>
    rw [he] at hRed hw
    have h := reduced_chamber_crossing hdis p tail hRed hz
    have ht : tail = [] := by
      by_contra hn
      exact ((mem_openingPhysicalChamber_iff D d _).mp hw p.1 p.2) (h.2 hn)
    subst tail
    simp only [openingFoldWord,List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,
      mul_one] at hw ⊢
    rcases p with ⟨v,s⟩
    cases s
    · let x := (openingFoldGenerator D d v)⁻¹ • z
      have hx : openingFoldGenerator D d v • x = z := smul_inv_smul _ _
      have h' := hSide v x hw (hx.symm ▸ hz)
      rw [hx] at h'
      change S x = (openingFoldGenerator D e v)⁻¹ • S z
      rw [h',inv_smul_smul]
    · exact hSide v z hz hw

theorem OpeningChamberAtlas.representative (A : OpeningChamberAtlas D d) (z : ℍ) :
    ∃ a : FreeGroup (OpeningFoldIndex t), z ∈ (fun w : ℍ => openingFoldHom D d a • w) ''
      openingPhysicalChamber D d := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show z ∈ ⋃ i, A.cell i by rw [A.covers]; exact mem_univ _)
  exact ⟨A.word i,A.placed i hi⟩

/-- The free-group formula on each physical translate is well defined,
including boundary points, and defines a continuous map on the full plane. -/
theorem OpeningChamberAtlas.continuous_extension (A : OpeningChamberAtlas D d)
    (hdis : Pairwise fun i j : OpeningFoldIndex t × Bool =>
      Disjoint (closure (openingFoldExterior D d i.1 i.2))
        (closure (openingFoldExterior D d j.1 j.2)))
    (S : ℍ ≃ₜ ℍ)
    (hSide : ∀ v z, z ∈ openingPhysicalChamber D d →
      openingFoldGenerator D d v • z ∈ openingPhysicalChamber D d →
      S (openingFoldGenerator D d v • z) = openingFoldGenerator D e v • S z) :
    ∃ f : ℍ → ℍ, Continuous f ∧ ∀ a z, z ∈ openingPhysicalChamber D d →
      f (openingFoldHom D d a • z) = openingFoldHom D e a • S z := by
  let g := openingFoldHom D d
  let k := openingFoldHom D e
  let F (a : FreeGroup (OpeningFoldIndex t)) (w : ℍ) := k a • S ((g a)⁻¹ • w)
  let f (z : ℍ) := F (A.representative z).choose z
  have hEq (a : FreeGroup (OpeningFoldIndex t)) (z : ℍ) (hz : z ∈ openingPhysicalChamber D d) :
      f (g a • z) = k a • S z := by
    let b := (A.representative (g a • z)).choose
    have hb : (g b)⁻¹ • (g a • z) ∈ openingPhysicalChamber D d := by
      obtain ⟨w,hw,he⟩ := (A.representative (g a • z)).choose_spec
      change g b • w = g a • z at he
      rwa [← he,inv_smul_smul]
    have hm : g (b⁻¹*a) • z ∈ openingPhysicalChamber D d := by
      rwa [map_mul,map_inv,mul_smul]
    have hh := paired_chamber_word hdis S hSide (b⁻¹*a) z hz hm
    change k b • S ((g b)⁻¹ • (g a • z)) = k a • S z
    change S (g (b⁻¹*a) • z) = k (b⁻¹*a) • S z at hh
    rw [map_mul,map_inv,mul_smul,map_mul,map_inv,mul_smul] at hh
    rw [hh,smul_inv_smul]
  refine ⟨f,?_,hEq⟩
  apply A.finite.continuous A.covers A.closed
  intro i
  have hF : Continuous (F (A.word i)) := by
    unfold F
    exact ((Homeomorph.smul (k (A.word i))).continuous.comp
      (S.continuous.comp (Homeomorph.smul ((g (A.word i))⁻¹)).continuous))
  apply hF.continuousOn.congr
  intro z hz
  obtain ⟨x,hx,rfl⟩ := A.placed i hz
  change f (g (A.word i) • x) = k (A.word i) • S ((g (A.word i))⁻¹ • (g (A.word i) • x))
  rw [hEq _ _ hx,inv_smul_smul]

end WP.V5.Brownian.BC.OpeningHead
