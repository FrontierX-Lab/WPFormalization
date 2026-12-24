import Papers.WP.Proof.Local.ConformalWitness.OpenOneFace.ActualCover

/-! An actual open neighborhood of the original two-loop graph whose whole
complement is path connected, from its literal signed geometric incidences. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.OpenOneFace

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.ThinTubes WP.V5.Local.ConformalWitness.RootSectors
open WP.V5.Local.ConformalWitness.SectorIndices WP.V5.Local.ConformalWitness.RibbonOrder

/-- The actual original graph has arbitrarily small actual open neighborhoods
with ONE path-connected complement. No neighborhood rotation, component
count, positive genus or probability conclusion is an input. -/
theorem exists_actual_open_one_face (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a)
    (U : Set (OrbitSurface Gamma)) (hU : IsOpen U)
    (hNU : (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ⊆ U) :
    ∃ V : Set (OrbitSurface Gamma), IsOpen V ∧
      (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ⊆ V ∧ V ⊆ U ∧
      IsPathConnected (V \ (⋃ i : Fin 2, range (projectedSegment Gamma (a i)))) := by
  obtain ⟨r, _, hrootB, x, y, z, ed, hePoints, heOpp, hF0, hF0U,
    hS, _, hSCover, _, _, hEdges⟩ :=
    exists_actual_named_edge_germs Gamma a ha hf hcross hAlt U hU hNU
  let p0 := dartCircle a hAlt (0, false)
  let q0 := nonpoleDartCircle a hAlt x
  let q1 := nonpoleDartCircle a hAlt y
  let q2 := nonpoleDartCircle a hAlt z
  let F0 := projection Gamma ∘ diskLift r hrootB
  let S := rootSectorImage Gamma r hrootB p0 q0 q1 q2
  let N := ⋃ i : Fin 2, range (projectedSegment Gamma (a i))
  obtain ⟨s0, t0, _, _, _, hv0, eps0, heps0, hB0, hFA, hFAU, hGA,
    hAp, hAm, hhead0, htail0, hGermA⟩ := hEdges 0
  obtain ⟨s1, t1, _, _, _, hv1, eps1, heps1, hB1, hFB, hFBU, hGB,
    hBp, hBm, hhead1, htail1, hGermB⟩ := hEdges 1
  let FA := projection Gamma ∘ liftRectangle (radialVector (a 0)) hv0 s0 t0 eps0 hB0
  let FB := projection Gamma ∘ liftRectangle (radialVector (a 1)) hv1 s1 t1 eps1 hB1
  let Ap := FA '' {p | 0 < p.val.2}
  let Am := FA '' {p | p.val.2 < 0}
  let Bp := FB '' {p | 0 < p.val.2}
  let Bm := FB '' {p | p.val.2 < 0}
  let V := (range F0 ∪ range FA) ∪ range FB
  have hV : IsOpen V := (hF0.isOpen_range.union hFA.isOpen_range).union hFB.isOpen_range
  have hNV : N ⊆ V := support_subset_root_two_rectangles Gamma a (range F0)
    s0 t0 s1 t1 hv0 hv1 eps0 eps1 heps0 heps1 hB0 hB1 hhead0 htail0 hhead1 htail1
  have hVU : V ⊆ U := union_subset (union_subset hF0U hFAU) hFBU
  have he0 : ed 0 = (0, false) := by
    apply dartCircle_injective hAlt
    exact (hePoints 0).symm
  have he2 : ed 2 = (0, true) := by
    have h := heOpp 0
    rw [he0] at h
    exact h
  have hslotA : ed.symm (0, false) = 0 := by
    apply ed.injective
    rw [Equiv.apply_symm_apply, he0]
  have hslotB : ed.symm (1, false) = 1 ∨ ed.symm (1, false) = 3 := by
    have hn0 : ed.symm (1, false) ≠ 0 := by
      intro he
      have hh := ed.apply_symm_apply (1, false)
      rw [he, he0] at hh
      exact Fin.zero_ne_one (congrArg Prod.fst hh)
    have hn2 : ed.symm (1, false) ≠ 2 := by
      intro he
      have hh := ed.apply_symm_apply (1, false)
      rw [he, he2] at hh
      exact Fin.zero_ne_one (congrArg Prod.fst hh)
    omega
  have hAover (terminal positive : Bool) :
      ((if positive then Ap else Am) ∩ S (endSideIndex 0 terminal positive)).Nonempty := by
    obtain ⟨p, _, hp, hmem⟩ := hGermA terminal positive univ isOpen_univ (mem_univ _)
    rw [hslotA] at hmem
    cases positive
    · exact ⟨FA p, ⟨p, hp, rfl⟩, hmem⟩
    · exact ⟨FA p, ⟨p, hp, rfl⟩, hmem⟩
  have hBover (terminal positive : Bool) :
      ((if positive then Bp else Bm) ∩
        S (endSideIndex (ed.symm (1, false)) terminal positive)).Nonempty := by
    obtain ⟨p, _, hp, hmem⟩ := hGermB terminal positive univ isOpen_univ (mem_univ _)
    cases positive
    · exact ⟨FB p, ⟨p, hp, rfl⟩, hmem⟩
    · exact ⟨FB p, ⟨p, hp, rfl⟩, hmem⟩
  have hAm0 : (Am ∩ S 0).Nonempty := hAover false false
  have hAm1 : (Am ∩ S 1).Nonempty := hAover true false
  have hAp2 : (Ap ∩ S 2).Nonempty := hAover true true
  have hAp3 : (Ap ∩ S 3).Nonempty := hAover false true
  have hAc : range FA \ N = Ap ∪ Am := rectangle_range_sdiff Gamma (a 0) hv0 s0 t0 eps0 hB0 N hGA
  have hBc : range FB \ N = Bp ∪ Bm := rectangle_range_sdiff Gamma (a 1) hv1 s1 t1 eps1 hB1 N hGB
  have hR : range F0 \ N = S 0 ∪ S 1 ∪ S 2 ∪ S 3 := by
    exact hSCover.symm.trans (iUnion_fin_four S)
  have hVc : V \ N = (S 0 ∪ S 1 ∪ S 2 ∪ S 3) ∪ (Ap ∪ Am) ∪ (Bp ∪ Bm) := by
    change ((range F0 ∪ range FA) ∪ range FB) \ N = _
    rw [union_sdiff_distrib, union_sdiff_distrib, hR, hAc, hBc]
  refine ⟨V, hV, hNV, hVU, ?_⟩
  rw [hVc]
  rcases hslotB with hslot | hslot
  · have hBm1 : (Bm ∩ S 1).Nonempty := by
      have hh := hBover false false
      rw [hslot] at hh
      exact hh
    have hBm2 : (Bm ∩ S 2).Nonempty := by
      have hh := hBover true false
      rw [hslot] at hh
      exact hh
    have hBp0 : (Bp ∩ S 0).Nonempty := by
      have hh := hBover false true
      rw [hslot] at hh
      exact hh
    have hc := eight_piece_pathConnected (S 0) (S 1) (S 2) (S 3) Ap Am Bm Bp
      (hS 0) (hS 1) (hS 2) (hS 3) hAp hAm hBm hBp hAm0 hAm1 hAp2 hAp3 hBm1 hBm2 hBp0
    have he : S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ Ap ∪ Am ∪ Bm ∪ Bp =
        (S 0 ∪ S 1 ∪ S 2 ∪ S 3) ∪ (Ap ∪ Am) ∪ (Bp ∪ Bm) := by ac_rfl
    exact he ▸ hc
  · have hBp1 : (Bp ∩ S 1).Nonempty := by
      have hh := hBover true true
      rw [hslot] at hh
      exact hh
    have hBp2 : (Bp ∩ S 2).Nonempty := by
      have hh := hBover false true
      rw [hslot] at hh
      exact hh
    have hBm0 : (Bm ∩ S 0).Nonempty := by
      have hh := hBover true false
      rw [hslot] at hh
      exact hh
    have hc := eight_piece_pathConnected (S 0) (S 1) (S 2) (S 3) Ap Am Bp Bm
      (hS 0) (hS 1) (hS 2) (hS 3) hAp hAm hBp hBm hAm0 hAm1 hAp2 hAp3 hBp1 hBp2 hBm0
    have he : S 0 ∪ S 1 ∪ S 2 ∪ S 3 ∪ Ap ∪ Am ∪ Bp ∪ Bm =
        (S 0 ∪ S 1 ∪ S 2 ∪ S 3) ∪ (Ap ∪ Am) ∪ (Bp ∪ Bm) := by ac_rfl
    exact he ▸ hc

end WP.V5.Local.ConformalWitness.OpenOneFace
