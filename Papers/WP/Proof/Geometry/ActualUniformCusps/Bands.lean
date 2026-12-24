import Papers.WP.Proof.Geometry.ActualUniformCusps.Tails

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.UniformCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)

abbrev CuspBand (j:Fin C.atlas.count) (Y:ℝ):=
  Icc (0:ℝ) 1 × Icc (C.atlas.height j) (max (C.atlas.height j) Y)

def bandMap (j:Fin C.atlas.count) (Y:ℝ) (p:CuspBand C j Y):OrbitSurface C.lift.group:=
  Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) p.1.val
    ⟨p.2.val,lt_of_lt_of_le (C.atlas.height_pos j) p.2.property.1⟩

lemma band_map_continuous (j:Fin C.atlas.count) (Y:ℝ):Continuous (bandMap C j Y) := by
  apply (OrbitSurface.continuous_projection C.lift.group).comp
  apply (continuous_const_smul (C.atlas.scaling j)).comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p:CuspBand C j Y=>(p.1.val:ℂ)+(p.2.val:ℂ)*Complex.I)
  fun_prop

lemma band_range_compact (j:Fin C.atlas.count) (Y:ℝ):IsCompact (range (bandMap C j Y)):=
  isCompact_range (band_map_continuous C j Y)

/-- The new core is the literal complement of the SAME source uniform tails. -/
def uniformCore (e:ℝ) (he:0<e):Set (OrbitSurface C.lift.group):=
  (⋃j:Fin C.atlas.count,range (uniformTail C j e he))ᶜ

lemma uniform_core_closed (e:ℝ) (he:0<e):IsClosed (uniformCore C e he):=
  (isOpen_iUnion (fun j=>uniform_tail_range_open C j e he)).isClosed_compl

lemma uniform_core_subset (e:ℝ) (he:0<e):
    uniformCore C e he ⊆ C.atlas.core ∪ ⋃j:Fin C.atlas.count,range (bandMap C j (uniformHeight e)) := by
  intro p hp
  by_cases hold:p∈C.atlas.core
  · exact Or.inl hold
  right
  have hext:p∈(Set.univ \ C.atlas.core):=⟨Set.mem_univ _,hold⟩
  rw [C.atlas.exterior] at hext
  obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hext
  obtain ⟨q,hq⟩:=hj
  have hy:q.val.2 ≤ uniformHeight e:=by
    by_contra hnot
    have hy':uniformHeight e<q.val.2:=lt_of_not_ge hnot
    let q':Cusps.Cylinder (uniformHeight e):=⟨q.val,q.property.1,hy'⟩
    have hnew:uniformTail C j e he q'=p:=hq
    change p∉⋃j:Fin C.atlas.count,range (uniformTail C j e he) at hp
    exact hp (Set.mem_iUnion.mpr ⟨j,q',hnew⟩)
  let v:CuspBand C j (uniformHeight e):=
    (⟨q.val.1,q.property.1.1,q.property.1.2.le⟩,
      ⟨q.val.2,q.property.2.le,hy.trans (le_max_right _ _)⟩)
  exact Set.mem_iUnion.mpr ⟨j,v,hq⟩

/-- Compactness is actually proved from the old source core plus finitely
many TRUE closed cusp bands. No compactness of a replacement surface is a field. -/
theorem uniform_core_compact (e:ℝ) (he:0<e):IsCompact (uniformCore C e he) := by
  have hbands:IsCompact (⋃j:Fin C.atlas.count,range (bandMap C j (uniformHeight e))):=
    isCompact_iUnion (fun j=>band_range_compact C j (uniformHeight e))
  exact (C.atlas.compact_core.union hbands).of_isClosed_subset
    (uniform_core_closed C e he) (uniform_core_subset C e he)

end WP.V5.Spectral.UniformCusps
