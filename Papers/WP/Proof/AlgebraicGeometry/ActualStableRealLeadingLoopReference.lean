import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLoopStraight

/-! Return the straightened marked curves to the cofinite reference surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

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

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


variable {S : Fixed} {r : ℕ} {w : S.Words}
local notation "Γ" => S.Source.val
variable (ρ : S.Reps) (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
local notation "Y" => BorderedWP.markedImage ρ
local notation "m" => markedReferenceDeckEquiv ρ
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l

def InteriorWord (S : Fixed) (d : Deck S.Source.val) : Prop :=
  d ≠ 1 ∧ ∀ j, ¬ pslConjugateOrInverse (S.P.generator j) d

theorem axial {d : Deck Γ} (hd : d ≠ 1) (h : ∀ j, 0 < S.L j) :
    IsAxial (m d : PSL2) := by
  have hne : (m d : PSL2) ≠ 1 := fun e =>
    hd ((m).injective ((Subtype.ext e : m d = 1).trans (m).map_one.symm))
  by_contra hn
  have hpar := (parabolic_iff_not_axial_of_deck Y _ (m d).property hne).mpr hn
  obtain ⟨j,_,_,hj,_⟩ := (ρ.property.cusps d).mp hpar
  exact (h j).ne' hj

theorem native_axial {d : Deck Γ} (hd : InteriorWord S d)
    (hp : ∀ c : Deck Γ, ∀ n : ℕ, 2 ≤ n → c^n ≠ d) : IsAxial (d : PSL2) := by
  by_contra hn
  have hne : (d : PSL2) ≠ 1 := fun e => hd.1 (Subtype.ext e)
  have hpar := (parabolic_iff_not_axial_of_deck Γ _ d.property hne).mpr hn
  obtain ⟨j,y,z,_,hz⟩ := (S.P.complete d).mp hpar
  let p := MulAut.conj y (S.P.generator j)
  have he : d = p^z := by rw [←map_zpow]; exact hz
  apply hd.2 j
  rcases eq_or_inv_of_primitive_zpow p d hp z he with h|h
  · exact ⟨y,Or.inl h⟩
  exact ⟨y,Or.inr (h.trans (map_inv (MulAut.conj y) _).symm)⟩

theorem pull (h : ∀ i, 0 < S.L i) (b : Fin r → Deck Γ)
    (u : ∀ i, Loop l.group (δ (b i))) (hb : ∀ i, InteriorWord S (b i))
    (hd : ∀ i j, i ≠ j → Disjoint (u i).trace (u j).trace)
    (hn : ∀ i j, i ≠ j → ¬ pslConjugateOrInverse (b i) (b j)) :
    ∃ A : Fin r → PSLAxis Γ, IsSimpleCut Γ A ∧ ∀ i, (A i).deck = b i := by
  let _ : DiscreteTopology l.group := lift_discrete (Deck Y) l
  let _ : IsCancelSMul (Deck Y) ℍ := native_free_of_torsionFree (Deck Y) (Y).property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Y) l
  have hne (i j : Fin r) (hij : i ≠ j) : ¬ pslConjugateOrInverse (m (b i)) (m (b j)) := by
    intro he
    apply hn i j hij
    simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map (m).symm he
  obtain ⟨A,hA,hB⟩ := straightens l (fun i => m (b i)) u
    (fun i => axial ρ (hb i).1 h) hd hne
  have ha (i : Fin r) : IsAxial ((m).symm (A i).deck : PSL2) := by
    rw [hB,MulEquiv.symm_apply_apply]
    apply native_axial (hb i)
    intro c n hh e
    apply (A i).primitive (m c) n hh
    rw [←map_pow,e,hB]
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have he (a : Deck Y) (z : ℍ) :
      F.symm ((a : PSL2) • z) = ((m).symm a : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    exact congrArg (fun e : Deck Y => (e : PSL2) • z) ((m).apply_symm_apply a).symm
  obtain ⟨B,hB',hs⟩ := exists_geometrically_transported_simple_axes Y Γ A hA (m).symm F.symm he ha
  exact ⟨B,hs,fun i => by rw [hB',hB,MulEquiv.symm_apply_apply]⟩

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
