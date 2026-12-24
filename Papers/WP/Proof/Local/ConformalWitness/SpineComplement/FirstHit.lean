import Mathlib.Topology.Path
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone

/-! A real first-hit argument for a closed spine. No collar or pointwise
infinity-limit compatibility is assumed. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.SpineComplement

universe u

theorem path_before_closed_spine {X : Type u} [TopologicalSpace X]
    (G : Set X) (hG : IsClosed G) {x y : X} (hx : x ∉ G) (hy : y ∈ G)
    (p : Path x y) (V : Set X) (hV : IsOpen V) (hGV : G ⊆ V) :
    ∃ z ∈ V \ G, JoinedIn Gᶜ x z := by
  let T : Set unitInterval := p ⁻¹' G
  have hT : IsClosed T := hG.preimage p.continuous
  have hTne : T.Nonempty := ⟨1, by change p 1 ∈ G; simpa only [p.target] using hy⟩
  let tau : unitInterval := sInf T
  have htau : tau ∈ T := IsClosed.sInf_mem hTne hT
  have htauG : p tau ∈ G := htau
  have htau0 : tau ≠ 0 := by
    intro he
    rw [he, p.source] at htauG
    exact hx htauG
  have htauPos : (0 : unitInterval) < tau := lt_of_le_of_ne bot_le htau0.symm
  have hbefore (t : unitInterval) (ht : t < tau) : p t ∉ G := by
    intro hp
    have hle : tau ≤ t := sInf_le hp
    exact not_le_of_gt ht hle
  have hc : tau ∈ closure (Iio tau) := by
    rw [closure_Iio' (show (Iio tau).Nonempty from ⟨0, htauPos⟩)]
    exact (show tau ≤ tau from le_rfl)
  obtain ⟨t, htV, httau⟩ := (mem_closure_iff.mp hc) (p ⁻¹' V)
    (hV.preimage p.continuous) (hGV htauG)
  let f : unitInterval → unitInterval := fun s =>
    ⟨(s : ℝ) * (t : ℝ), mul_nonneg s.property.1 t.property.1,
      (show (s : ℝ) * (t : ℝ) ≤ (t : ℝ) from by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right s.property.2 t.property.1)).trans t.property.2⟩
  have hf : Continuous f :=
    (continuous_subtype_val.mul continuous_const).subtype_mk _
  have hf0 : f 0 = 0 := Subtype.ext (zero_mul _)
  have hf1 : f 1 = t := Subtype.ext (one_mul _)
  let q : Path x (p t) :=
    { toFun s := p (f s)
      continuous_toFun := p.continuous.comp hf
      source' := by rw [hf0, p.source]
      target' := by rw [hf1] }
  refine ⟨p t, ⟨htV, hbefore t httau⟩, q, ?_⟩
  intro s
  apply hbefore
  have hle : f s ≤ t := by
    change (s : ℝ) * (t : ℝ) ≤ (t : ℝ)
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right s.property.2 t.property.1)
  exact hle.trans_lt httau

/-- Reachability supplied by a spine deformation and the actual small open
complement imply whole complement path connectedness. -/
theorem complement_pathConnected_of_paths {X : Type u} [TopologicalSpace X]
    (G : Set X) (hG : IsClosed G)
    (hReach : ∀ x ∉ G, ∃ y ∈ G, Nonempty (Path x y))
    (V : Set X) (hV : IsOpen V) (hGV : G ⊆ V) (hConn : IsPathConnected (V \ G)) :
    IsPathConnected Gᶜ := by
  obtain ⟨b, hb⟩ := hConn.nonempty
  refine ⟨b, hb.2, ?_⟩
  intro x hx
  obtain ⟨y, hy, ⟨p⟩⟩ := hReach x hx
  obtain ⟨z, hz, hxz⟩ := path_before_closed_spine G hG hx hy p V hV hGV
  have hbz : JoinedIn Gᶜ b z :=
    (hConn.joinedIn b hb z hz).mono (fun _ h => h.2)
  exact hbz.trans hxz.symm

end WP.V5.Local.ConformalWitness.SpineComplement
