import Papers.WP.Proof.Local.ConformalWitness.SectorIndices.ActualSectorOverlaps

/-! A finite explicit path-connected union, for actual sector/band pieces.
Every intersection used below is supplied by the original geometric points. -/

open Set Topology

namespace WP.V5.Local.ConformalWitness.OpenOneFace

universe u

theorem eight_piece_pathConnected {X : Type u} [TopologicalSpace X]
    (S0 S1 S2 S3 Aplus Aminus Bbridge Bother : Set X)
    (h0 : IsPathConnected S0) (h1 : IsPathConnected S1)
    (h2 : IsPathConnected S2) (h3 : IsPathConnected S3)
    (hAp : IsPathConnected Aplus) (hAm : IsPathConnected Aminus)
    (hBr : IsPathConnected Bbridge) (hBo : IsPathConnected Bother)
    (hAm0 : (Aminus ∩ S0).Nonempty) (hAm1 : (Aminus ∩ S1).Nonempty)
    (hAp2 : (Aplus ∩ S2).Nonempty) (hAp3 : (Aplus ∩ S3).Nonempty)
    (hBr1 : (Bbridge ∩ S1).Nonempty) (hBr2 : (Bbridge ∩ S2).Nonempty)
    (hBo0 : (Bother ∩ S0).Nonempty) :
    IsPathConnected (S0 ∪ S1 ∪ S2 ∪ S3 ∪ Aplus ∪ Aminus ∪ Bbridge ∪ Bother) := by
  let C01 := (S0 ∪ Aminus) ∪ S1
  let C23 := (S2 ∪ Aplus) ∪ S3
  have h01 : IsPathConnected C01 := by
    have ha : (S0 ∩ Aminus).Nonempty := by
      obtain ⟨p, hpA, hp0⟩ := hAm0
      exact ⟨p, hp0, hpA⟩
    have hb : ((S0 ∪ Aminus) ∩ S1).Nonempty := by
      obtain ⟨p, hpA, hp1⟩ := hAm1
      exact ⟨p, Or.inr hpA, hp1⟩
    exact (h0.union hAm ha).union h1 hb
  have h23 : IsPathConnected C23 := by
    have ha : (S2 ∩ Aplus).Nonempty := by
      obtain ⟨p, hpA, hp2⟩ := hAp2
      exact ⟨p, hp2, hpA⟩
    have hb : ((S2 ∪ Aplus) ∩ S3).Nonempty := by
      obtain ⟨p, hpA, hp3⟩ := hAp3
      exact ⟨p, Or.inr hpA, hp3⟩
    exact (h2.union hAp ha).union h3 hb
  have ha : (C01 ∩ Bbridge).Nonempty := by
    obtain ⟨p, hpB, hp1⟩ := hBr1
    exact ⟨p, Or.inr hp1, hpB⟩
  have hb : ((C01 ∪ Bbridge) ∩ C23).Nonempty := by
    obtain ⟨p, hpB, hp2⟩ := hBr2
    exact ⟨p, Or.inr hpB, Or.inl (Or.inl hp2)⟩
  have hc : (((C01 ∪ Bbridge) ∪ C23) ∩ Bother).Nonempty := by
    obtain ⟨p, hpB, hp0⟩ := hBo0
    have hpC : p ∈ C01 := Or.inl (Or.inl hp0)
    exact ⟨p, Or.inl (Or.inl hpC), hpB⟩
  have hall := ((h01.union hBr ha).union h23 hb).union hBo hc
  have he : ((C01 ∪ Bbridge) ∪ C23) ∪ Bother =
      S0 ∪ S1 ∪ S2 ∪ S3 ∪ Aplus ∪ Aminus ∪ Bbridge ∪ Bother := by
    dsimp only [C01, C23]
    ac_rfl
  exact he ▸ hall

end WP.V5.Local.ConformalWitness.OpenOneFace
