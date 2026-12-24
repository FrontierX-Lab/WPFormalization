import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginReducedQuotientTree

/-! The true physical darts read the cyclically ordered neighbours of
every actual physical tile, including the one genuine side of each cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

/-- A genuine directed side starting at the fixed original physical cell. -/
abbrev ActualOriginReducedSidesAt (t : Cell) :=
  {s : {q : Side // ActualOriginReducedSide S i q} // s.val.1 = t}

/-- Every edge in the actual reduced graph at a fixed original cell is
read by its unique actual oriented side at that cell. -/
def actualOriginReducedSideNeighborEquiv
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) (t : Cell) :
    ActualOriginReducedSidesAt S i t ≃
      (actualOriginReducedQuotientGraph S i hf h).neighborSet t := by
  let D := {s : Side // ActualOriginReducedSide S i s}
  let mate := actualOriginReducedSideMate S i hf h
  let G := actualOriginReducedQuotientGraph S i hf h
  obtain ⟨_,hNo,hUnique⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  let f (s : ActualOriginReducedSidesAt S i t) : G.neighborSet t :=
    ⟨(mate s.val).val.1,by
      change t ≠ (mate s.val).val.1 ∧
        ∃ d : D, d.val.1 = t ∧ (mate d).val.1 = (mate s.val).val.1
      refine ⟨?_,s.val,s.property,rfl⟩
      intro he
      exact hNo s.val (s.property.trans he)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro s q he
    have hm : (mate s.val).val.1 = (mate q.val).val.1 := congrArg Subtype.val he
    apply Subtype.ext
    exact hUnique (Prod.ext (s.property.trans q.property.symm) hm)
  · rintro ⟨x,hx⟩
    change t ≠ x ∧ ∃ d : D, d.val.1 = t ∧ (mate d).val.1 = x at hx
    obtain ⟨_,d,hd,he⟩ := hx
    exact ⟨⟨d,hd⟩,Subtype.ext he⟩

private def actualOriginPositiveSidesEquiv (t : ActualOriginPositiveFanCell S i) :
    Fin 3 ≃ ActualOriginReducedSidesAt S i (.inl t) where
  toFun k := ⟨⟨(.inl t,k),trivial⟩,rfl⟩
  invFun s := s.val.val.2
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext s.property.symm rfl

private def actualOriginRetainedSidesEquiv (t : ActualOriginNullFanCell S i) :
    Unit ≃ ActualOriginReducedSidesAt S i (.inr t) where
  toFun _ := ⟨⟨(.inr t,0),rfl⟩,rfl⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv s := by
    obtain ⟨⟨⟨p,k⟩,hp⟩,he⟩ := s
    change p = .inr t at he
    subst p
    have hk : k = 0 := hp
    subst k
    rfl

/-- The original finite tree has exactly the original trivalent positive
cells and the original univalent retained cusps. -/
theorem actual_origin_reduced_quotient_degrees
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) :
    let G := actualOriginReducedQuotientGraph S i hf h
    (∀ t : ActualOriginPositiveFanCell S i, Nat.card (G.neighborSet (.inl t)) = 3) ∧
      ∀ t : ActualOriginNullFanCell S i, Nat.card (G.neighborSet (.inr t)) = 1 := by
  intro G
  constructor
  · intro t
    have hE := (actualOriginPositiveSidesEquiv S i t).trans
      (actualOriginReducedSideNeighborEquiv S i hn hf hArea h (.inl t))
    exact (Nat.card_congr hE).symm.trans (Nat.card_fin 3)
  · intro t
    exact (Nat.card_congr ((actualOriginRetainedSidesEquiv S i t).trans
      (actualOriginReducedSideNeighborEquiv S i hn hf hArea h (.inr t)))).symm.trans (by simp)

end WP.V5.Brownian.BC
