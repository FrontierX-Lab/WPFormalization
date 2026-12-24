import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.ContourCensus

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def dartPairEquiv (G : SimpleGraph V) : G.Dart≃{a : V×V // G.Adj a.1 a.2} where
  toFun d := ⟨d.toProd,d.adj⟩
  invFun a := ⟨a.val,a.property⟩
  left_inv d := by cases d;rfl
  right_inv a := by cases a;rfl

lemma graph_dart_energy (G : SimpleGraph V) [DecidableRel G.Adj] (f : V→ℝ) :
    (∑ d : G.Dart,(f d.fst-f d.snd)^2)=2*dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
  classical
  have he : (∑ d : G.Dart,(f d.fst-f d.snd)^2)=
      ∑ i : V,∑ j : V,if G.Adj i j then (f i-f j)^2 else 0 := by
    calc
      _=∑ a : {a : V×V // G.Adj a.1 a.2},(f a.val.1-f a.val.2)^2 :=
        Fintype.sum_equiv (dartPairEquiv G) _ _ (fun _ => rfl)
      _=∑ a : V×V,if G.Adj a.1 a.2 then (f a.1-f a.2)^2 else 0 := by
        rw [←sum_subtype (univ.filter (fun a : V×V => G.Adj a.1 a.2)) (by intro a;simp)
          (fun a : V×V => (f a.1-f a.2)^2),sum_filter]
      _=_ := Fintype.sum_prod_type _
  have hh := G.lapMatrix_toLinearMap₂' ℝ f
  rw [toLinearMap₂'_apply'] at hh
  rw [he]
  linarith

lemma contour_energy_doubled (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : V} (p : G.Walk r r) (hc : ∀ d : G.Dart,p.darts.count d=1) (f : V→ℝ) :
    (∑ i∈range p.length,(f (p.getVert (i+1))-f (p.getVert i))^2)=
      2*dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
  rw [←walk_edge_sum_range,contour_sum_darts p hc]
  convert graph_dart_energy G f using 1
  apply sum_congr rfl
  intro d _
  ring

lemma graph_lap_energy_mono (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T≤G) (f : V→ℝ) : dotProduct f (T.lapMatrix ℝ *ᵥ f)≤dotProduct f (G.lapMatrix ℝ *ᵥ f) := by
  rw [←toLinearMap₂'_apply' (T.lapMatrix ℝ) f f,T.lapMatrix_toLinearMap₂' ℝ f,
    ←toLinearMap₂'_apply' (G.lapMatrix ℝ) f f,G.lapMatrix_toLinearMap₂' ℝ f]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ)≤2)
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases ht : T.Adj i j
  · simp only [ht,hTG ht,ite_true]
    exact le_rfl
  · simp only [ht,ite_false]
    split_ifs <;> positivity

end WP.V5.CoefficientsVolume.GraphCycleLowCount
