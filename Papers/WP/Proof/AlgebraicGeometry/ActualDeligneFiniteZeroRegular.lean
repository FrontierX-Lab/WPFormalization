import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneZeroFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnramifiedProper

/-! A finite zero scheme on a reduced connected curve avoids every
generic point. Its equation is regular on arbitrary smaller open sets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

theorem not_closed [NoetherianSpace X] [ConnectedSpace X]
    (hd : topologicalKrullDim X = 1) (C : Set X) (hc : C ∈ irreducibleComponents X) :
    ¬IsClosed ({hc.1.genericPoint} : Set X) := by
  let η := hc.1.genericPoint
  intro h
  have hp : IsGenericPoint η C :=
    hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  have he : C = {η} := hp.symm.trans h.closure_eq
  let F := {W ∈ irreducibleComponents X | η ∉ W}
  have hf : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  have hh : IsClosed (⋃₀ F) := by
    rw [Set.sUnion_eq_biUnion]
    exact hf.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hs : ({η} : Set X) = (⋃₀ F)ᶜ := by
    apply Set.Subset.antisymm
    · rintro _ rfl ⟨W,hW,hw⟩
      exact hW.2 hw
    intro x hx
    let W := irreducibleComponent x
    have hw := irreducibleComponent_mem_irreducibleComponents x
    have hη : η ∈ W := by
      by_contra h'
      exact hx ⟨W,⟨hw,h'⟩,mem_irreducibleComponent⟩
    have hcw : C ⊆ W := by rw [he]; exact Set.singleton_subset_iff.mpr hη
    rw [← he]
    exact hc.2 hw.1 hcw mem_irreducibleComponent
  have hall := (show IsClopen ({η} : Set X) from ⟨h,hs.symm ▸ hh.isOpen_compl⟩).eq_univ
    (Set.singleton_nonempty _)
  let _ : Subsingleton ↥X := (Set.subsingleton_univ_iff).mp (hall ▸ Set.subsingleton_singleton)
  have hd' := topologicalKrullDim_zero_of_discreteTopology ↥X
  rw [hd] at hd'
  exact (by decide : ¬((1 : WithBot ℕ∞) ≤ 0)) hd'

theorem regular [IsNoetherian X] [IsReduced X] {U : X.Opens}
    (t : Γ(X,U)) (h : ∀ (C : Set X) (hc : C ∈ irreducibleComponents X),
      hc.1.genericPoint ∈ U → hc.1.genericPoint ∈ X.basicOpen t)
    (V : X.Opens) (e : V ≤ U) :
    IsLeftRegular (openCoefficientRestriction e t) := by
  intro a b he
  change openCoefficientRestriction e t * a = openCoefficientRestriction e t * b at he
  have hh : openCoefficientRestriction e t * (a - b) = 0 := by rw [mul_sub,he,sub_self]
  have hb : V ⊓ X.basicOpen t ⊓ X.basicOpen (a - b) = ⊥ := by
    rw [← X.basicOpen_res t (homOfLE e).op, ← X.basicOpen_mul]
    change X.basicOpen (openCoefficientRestriction e t * (a - b)) = ⊥
    rw [hh, Scheme.basicOpen_zero]
  apply sub_eq_zero.mp
  apply isNilpotent_iff_eq_zero.mp
  apply (X.isNilpotent_iff_basicOpen_eq_bot_of_isCompact (NoetherianSpace.isCompact _) _).mpr
  apply le_bot_iff.mp
  intro x hx
  have hc := irreducibleComponent_mem_irreducibleComponents x
  have hp := hc.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hc)
  have hy := (hp.specializes mem_irreducibleComponent).mem_open (X.basicOpen (a - b)).isOpen hx
  have hv := X.basicOpen_le _ hy
  have hu := h _ hc (e hv)
  have hbot : hc.1.genericPoint ∈ (⊥ : X.Opens) := hb.le ⟨⟨hv,hu⟩,hy⟩
  exact False.elim hbot

theorem misses {K : Type} [Field K] [NoetherianSpace X]
    (p : X ⟶ pt K) [LocallyOfFiniteType p] (i : Y ⟶ X) [IsClosedImmersion i] [Finite ↥Y]
    (hd : topologicalKrullDim X = 1) (ht : Function.Surjective (constants p))
    (C : Set X) (hc : C ∈ irreducibleComponents X) :
    hc.1.genericPoint ∉ Set.range i := by
  rintro ⟨y,hy⟩
  let _ : Nonempty ↥X := ⟨i y⟩
  let _ := actualFieldScheme_connected_of_groundConstants_surjective p ht
  let _ : JacobsonSpace ↥Y := LocallyOfFiniteType.jacobsonSpace (i ≫ p)
  let _ : DiscreteTopology ↥Y := inferInstance
  apply not_closed hd C hc
  rw [← hy, ← Set.image_singleton]
  exact i.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
