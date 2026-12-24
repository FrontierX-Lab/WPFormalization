import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurvilinearProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerPencilAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricCoveringPencil

/-! A denominator avoiding all nodes and a simultaneous generator for their first jets. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of K))

abbrev Nodes := {x : X // x ∉ actualSmoothLineLocus p}

theorem nodes_generic (hn : AtWorstNodal p)
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) : hZ.1.genericPoint ∈ actualSmoothLineLocus p :=
  (actualSmoothLineLocus_mem_iff p _).mpr <|
    actualNodal_componentGenericPoint_smoothAt p hn hZ
      (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))

theorem nodes_finite [NoetherianSpace X] (hn : AtWorstNodal p) : Finite (Nodes p) :=
  (actualNodalCurve_outsideGenericOpen_finite p hn _ (nodes_generic p hn)).to_subtype

theorem nodes_closed (hn : AtWorstNodal p) (j : Nodes p) : IsClosed ({j.val} : Set X) :=
  actualNodalCurve_pointOutsideGenericOpen_closed p hn _ (nodes_generic p hn) _ j.property

variable {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

theorem denominator [NoetherianSpace X] [Infinite K]
    (hn : AtWorstNodal p) (hu : ∀ i j, IsUnit (u i j))
    (h : ∀ x : X, ∃ s : L 1, x ∈ D s) :
    ∃ s t : L 1, D s ⊔ D t = ⊤ ∧ ∀ j : Nodes p, j.val ∈ D t := by
  let _ : Finite (Nodes p) := nodes_finite p hn
  let _ : Finite (irreducibleComponents X) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).to_subtype
  let f : Nodes p ⊕ ↥(irreducibleComponents X) → X :=
    Sum.elim Subtype.val (fun C => C.property.1.genericPoint)
  obtain ⟨t, ht⟩ := exists_actualZariskiLinePowerSection_nonvanishingAtFinitePoints
    (K := K) p O u f one_pos hu (fun i => h (f i))
  let _ : Finite {x : X // x ∉ D t} :=
    (actualNodalCurve_outsideGenericOpen_finite p hn (D t)
      (fun Z hZ => ht (.inr ⟨Z,hZ⟩))).to_subtype
  obtain ⟨s, hs⟩ := exists_actualZariskiLinePowerSection_nonvanishingAtFinitePoints
    (K := K) p O u (fun i : {x : X // x ∉ D t} => i.val) one_pos hu (fun i => h i.val)
  exact ⟨s,t,top_unique (fun x _ => or_iff_not_imp_right.mpr fun hx => hs ⟨x,hx⟩),
    fun j => ht (.inl j)⟩

set_option maxHeartbeats 1300000 in
-- Local generators are prescribed over the actual section ring of the chosen affine chart.
theorem node_jet [IsAlgClosed K] [NoetherianSpace X] [IsLocallyNoetherian X] [LocallyOfFiniteType p]
    (hn : AtWorstNodal p) (V : X.Opens) (hV : IsAffineOpen V) (hJ : ∀ j : Nodes p, j.val ∈ V) :
    ∃ b : Γ(X, V), ∀ j : Nodes p, ∃ v : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) = Ideal.span {X.presheaf.germ V j.val (hJ j) b, v} := by
  let _ : Finite (Nodes p) := nodes_finite p hn
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra p V
  choose ε hKer using fun j : Nodes p =>
    exists_actualAffineClosedPointEvaluation p V hV ⟨j.val, hJ j⟩ (nodes_closed p hn j)
  have hInj : Function.Injective (fun j => RingHom.ker (ε j).toRingHom) := by
    intro i j hij
    change RingHom.ker (ε i).toRingHom = RingHom.ker (ε j).toRingHom at hij
    rw [hKer i, hKer j] at hij
    have h : hV.isoSpec.hom ⟨i.val, hJ i⟩ = hV.isoSpec.hom ⟨j.val, hJ j⟩ :=
      PrimeSpectrum.ext hij
    have h' := hV.isoSpec.hom.isOpenEmbedding.injective h
    exact Subtype.ext (congrArg (fun x : V.toScheme => V.ι x) h')
  have hParameters (j : Nodes p) : ∃ a v : X.presheaf.stalk j.val,
      maximalIdeal (X.presheaf.stalk j.val) = Ideal.span {a, v} := by
    rcases hn j.val with hSmooth | hNode
    · exact (j.property ((actualSmoothLineLocus_mem_iff p j.val).mpr hSmooth)).elim
    · obtain ⟨c⟩ := hNode
      exact actualNodeNeighbourhood_stalkParameters c
  choose a v hPair using hParameters
  have ha (j : Nodes p) : a j ∈ maximalIdeal (X.presheaf.stalk j.val) :=
    (hPair j).symm ▸ Ideal.subset_span (by simp)
  choose c _ hJet using fun j : Nodes p =>
    actualAffineGerm_realizesFirstOrderJet p V hV j.val (hJ j) (ε j) (hKer j) (a j) (ha j)
  obtain ⟨b, hb⟩ := actualAffinePrescribeResidueJets ε hInj (fun _ => 2) c
  exact ⟨b, fun j => ⟨v j, actualLocalParameters_replaceModuloSquare (a j) (v j) _ (hPair j)
    (hJet j b (hb j))⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
