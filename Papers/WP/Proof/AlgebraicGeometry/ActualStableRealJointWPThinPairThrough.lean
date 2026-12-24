import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairStabilizer

/-! Equivalence of the raw short-pair condition in the retained subgroup and in the parent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

def close (S : Fixed) (i j : Fin S.n) (R : ℝ) (d : S.Words → ℝ) : Prop :=
  ∃ a b : Deck S.Source.val, pslConjugateOrInverse (S.P.generator i) a ∧
    pslConjugateOrInverse (S.P.generator j) b ∧ d (label a b) ∈ Ioo 0 R

theorem moment (i j : Fin S.n) {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2) (y : S.X) :
    pairMoment i j (S.proj y) < R ^ 2 / 2 ↔ close S i j R (Graft.lengths y) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  have hc : R ^ 2 / 2 ≤ 1 := by nlinarith
  change pairMoment i j (BorderedWP.toModuli ρ) < _ ↔ _
  rw [pairMoment_lt i j ρ hc]
  constructor
  · rintro ⟨a,b,ha,hb,hn,hv⟩
    have hp : 0 < physicalLength (ρ.val.hom (b * a)) := by
      refine lt_of_le_of_ne ?_ (Ne.symm hn)
      unfold physicalLength
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨z,rfl⟩
      exact dist_nonneg
    exact ⟨a,b,ha,hb,hp,show physicalLength (ρ.val.hom (b * a)) < R by nlinarith⟩
  rintro ⟨a,b,ha,hb,hv⟩
  change physicalLength (ρ.val.hom (b * a)) ∈ Ioo 0 R at hv
  exact ⟨a,b,ha,hb,hv.1.ne',by nlinarith [hv.1,hv.2]⟩

theorem through {T : Fixed} {w : S.Words} (K : NeckCut S 1 w)
    (v : Vertex Γ K.axis) (f : Deck T.Source.val →* Deck Γ)
    (hf : ∀ d, f d • v = v) (ho : ∀ g : Deck Γ, g • v = v → ∃ d, f d = g)
    {i j : Fin S.n} {k m : Fin T.n}
    (hc : pslConjugateOrInverse (S.P.generator i) (f (T.P.generator k)))
    (hd : pslConjugateOrInverse (S.P.generator j) (f (T.P.generator m)))
    {R : ℝ} (hl : R ≤ 1 / 2) (hg : 3 ≤ S.g) (hne : j ≠ i)
    (y : S.X) (hw : Graft.lengths y w ∈ Ioo 0 (1 / 2)) :
    close S i j R (Graft.lengths y) ↔
      close T k m R (fun z => Graft.lengths y (carry f z)) := by
  obtain ⟨ρ,rfl⟩ := Quot.exists_rep y
  constructor
  · rintro ⟨a,b,ha,hb,hu⟩
    change physicalLength (ρ.val.hom (b*a)) ∈ Ioo 0 R at hu
    obtain ⟨u,hu₁,hu₂⟩ := common_short K ρ hg hw hne ha hb ⟨hu.1,hu.2.trans_le hl⟩
    obtain ⟨t,c,ht,hc',ha'⟩ := transport v f hf hc ha hu₁
    obtain ⟨d,hd',hb'⟩ := pull v f hf ho hd hb hu₂ t ht
    refine ⟨c,d,hc',hd',?_⟩
    change physicalLength (ρ.val.hom (f d * f c)) ∈ Ioo 0 R
    have he : b * a = t * (f d * f c) * t⁻¹ := by rw [ha',hb']; group
    rwa [he,map_mul,map_mul ρ.val.hom t,map_inv,physicalLength_conjugate] at hu
  rintro ⟨c,d,hc',hd',hv⟩
  exact ⟨f c,f d,pslConjugateOrInverse_equivalence.trans hc (hom f hc'),
    pslConjugateOrInverse_equivalence.trans hd (hom f hd'),hv⟩

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
