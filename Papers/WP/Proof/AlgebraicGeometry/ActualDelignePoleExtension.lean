import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePoleConstant

/-! The simple pole extension criterion in a chart pulled back from another scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable


variable {K : Type} [Field K] {Y Z : Scheme.{0}}
    (y : pt K ⟶ Y) [IsClosedImmersion y]
local notation "res" => openCoefficientRestriction
local notation "D" => actualSectionComplement y
local notation "o" => IsLocalRing.closedPoint K

variable {V W : Y.Opens}

omit [IsClosedImmersion y] in
theorem open_point (t : Γ(Y,V)) : y o ∈ Y.basicOpen t ↔ y.app V t ≠ 0 := by
  constructor
  · intro hx h
    have hm : IsLocalRing.closedPoint K ∈ (pt K).basicOpen (y.app V t) := by
      rw [← Scheme.preimage_basicOpen]
      exact hx
    rw [h,Scheme.basicOpen_zero] at hm
    exact hm
  · intro h
    by_contra hm
    apply h
    apply isNilpotent_iff_eq_zero.mp
    apply ((pt K).isNilpotent_iff_basicOpen_eq_bot_of_isCompact (Set.toFinite _).isCompact _).mpr
    rw [← Scheme.preimage_basicOpen]
    apply bot_unique
    intro z hz
    have he : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst z
    exact (hm hz).elim

theorem pole_nonempty (hd : topologicalKrullDim Y = 1) : (D : Set Y).Nonempty := by
  by_contra hh
  have h (x : Y) : x = y o := by
    by_contra h'
    apply hh
    refine ⟨x,?_⟩
    change x ∉ Set.range y
    rintro ⟨z,rfl⟩
    exact h' (congrArg y (Subsingleton.elim _ _))
  let _ : Subsingleton ↥Y := ⟨fun x z => (h x).trans (h z).symm⟩
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥Y
  rw [hd] at h₀
  norm_num at h₀

theorem transported_constant [IsIntegral Y] {k : ℕ}
    (π : Y ⟶ pt K) (hy : y ≫ π = 𝟙 _) (P : PrestableFieldFibre π k)
    (hV : IsAffineOpen V) (hx : y o ∈ V)
    (t : Γ(Y,V)) (he : RingHom.ker (y.app V).hom = Ideal.span {t})
    (b : Γ(Y,V)) (hW : W = D) (w : Γ(Y,W))
    (hw : res (inf_le_left : V ⊓ W ≤ V) t * res inf_le_right w = res inf_le_left b)
    (hg : y o ∉ Y.basicOpen b ∨ ¬ Subsingleton (nativeStructureCohomology π 1)) :
    ∃ c : K, res le_top (constants π c) = w ∧ b = t * res le_top (constants π c) := by
  subst W
  let _ : Nonempty V := ⟨y o,hx⟩
  have ht : t ≠ 0 := by
    obtain ⟨x,hm⟩ := nonempty_preirreducible_inter V.isOpen (D).isOpen
      (show (V : Set Y).Nonempty from ⟨y o,hx⟩) (pole_nonempty y P.dimension)
    have h : x ∈ Y.basicOpen t := (zero_open y hV hx t he).ge hm
    intro hz
    rw [hz, Scheme.basicOpen_zero] at h
    exact h
  apply pole_constant y π hy P hV hx t (isRegular_iff_ne_zero'.mpr ht) he b w hw
  exact hg.imp_left (fun h => not_not.mp (fun h' => h ((open_point y b).mpr h')))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
