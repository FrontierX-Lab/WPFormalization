import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.PortPoint

/-! Finite literal broken chains through REAL graft triangles, with each
zero-cost gluing step and each within-piece distance charged explicitly. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.DecorationPath
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

open Classical in
def chainCharge (g : GraftedData) (x y : GraftRawPoint g) : ℝ :=
  if x.1=y.1 then dist x.2.val y.2.val else 0

lemma chainCharge_nonneg (g : GraftedData) (x y : GraftRawPoint g) : 0≤chainCharge g x y := by
  classical
  unfold chainCharge
  split_ifs <;> positivity

def ChainAdmissible (g : GraftedData) (n : ℕ) (p : Fin (n+1) → GraftRawPoint g) : Prop :=
  ∀ i : Fin n, (p i.castSucc).1=(p i.succ).1 ∨
    graftedGluePair g (p i.castSucc) (p i.succ) ∨ graftedGluePair g (p i.succ) (p i.castSucc)

def finiteChainLength (g : GraftedData) (n : ℕ) (p : Fin (n+1) → GraftRawPoint g) : ℝ :=
  ∑ i : Fin n, chainCharge g (p i.castSucc) (p i.succ)

lemma finiteChainLength_nonneg (g : GraftedData) (n : ℕ) (p : Fin (n+1) → GraftRawPoint g) :
    0≤finiteChainLength g n p := Finset.sum_nonneg fun _ _ => chainCharge_nonneg g _ _

lemma linkCost_le_charge (g : GraftedData) (x y : GraftRawPoint g)
    (h : x.1=y.1 ∨ graftedGluePair g x y ∨ graftedGluePair g y x) :
    graftedLinkCost g x y ≤ ENNReal.ofReal (chainCharge g x y) := by
  classical
  by_cases hg : graftedGluePair g x y ∨ graftedGluePair g y x
  · simp only [graftedLinkCost,hg,↓reduceIte,zero_le]
  · have hv : x.1=y.1 := h.resolve_right hg
    simp only [graftedLinkCost,hg,hv,↓reduceIte,chainCharge,edist_dist,le_refl]

lemma actual_chainEDistance_le_length (g : GraftedData) (n : ℕ)
    (p : Fin (n+1) → GraftRawPoint g) (hp : ChainAdmissible g n p) :
    graftedChainEDistance g (p 0) (p ⟨n,by omega⟩) ≤ ENNReal.ofReal (finiteChainLength g n p) := by
  classical
  have hc : graftedChainEDistance g (p 0) (p ⟨n,by omega⟩) ≤
      ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) := by
    unfold graftedChainEDistance
    calc
      _ ≤ ⨅ q : Fin (n+1) → GraftRawPoint g,
          if q 0=p 0 ∧ q ⟨n,by omega⟩=p ⟨n,by omega⟩ then
            ∑ i : Fin n, graftedLinkCost g (q i.castSucc) (q i.succ) else ∞ := iInf_le _ n
      _ ≤ if p 0=p 0 ∧ p ⟨n,by omega⟩=p ⟨n,by omega⟩ then
            ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) else ∞ := iInf_le _ p
      _ = _ := ite_eq_left ⟨rfl,rfl⟩
  calc
    _ ≤ ∑ i : Fin n, graftedLinkCost g (p i.castSucc) (p i.succ) := hc
    _ ≤ ∑ i : Fin n, ENNReal.ofReal (chainCharge g (p i.castSucc) (p i.succ)) :=
      Finset.sum_le_sum fun i _ => linkCost_le_charge g _ _ (hp i)
    _ = ENNReal.ofReal (finiteChainLength g n p) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => chainCharge_nonneg g _ _)).symm

lemma actual_projection_distance_le_length (g : GraftedData) (R : GraftMetricRegularity g)
    (n : ℕ) (p : Fin (n+1) → GraftRawPoint g) (hp : ChainAdmissible g n p) :
    dist (graftProjection g R (p 0)) (graftProjection g R (p ⟨n,by omega⟩)) ≤
      finiteChainLength g n p := by
  rw [projection_dist,graftedChainDistance]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (actual_chainEDistance_le_length g n p hp)
  simpa only [ENNReal.toReal_ofReal (finiteChainLength_nonneg g n p)] using h

end WP.V5.Brownian.BC.DecorationPath
