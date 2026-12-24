import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Subdivision

/-! A genuine finite embedded network from the periodic curve itself.
The constructor retains its complete original parameter and physical length. -/
noncomputable section
universe u
namespace WP.V5.Stage1.PrimitiveNetwork
open Set Finset WP.Critical.ShortConfiguration
open scoped Classical BigOperators
variable {X : Type u} [MetricSpace X]

/-- Subdivide only at actual self crossings and the original phase zero.
The finite crossing hypothesis is separately proved for actual primitives. -/
def periodicNetwork (f : ℝ → X) (ell : ℝ) (hell : 0 < ell)
    (hper : Function.Periodic f ell) (hLip : LipschitzWith 1 f)
    (hf : (badParameters f ell).Finite) : EmbeddedNetwork.{u,0} X where
  vertices := (periodicBreaks f ell hf).image f
  Edge := Fin (periodicBreaks f ell hf).card
  start := subdivisionStart (periodicBreaks f ell hf)
  finish := subdivisionEnd ell (periodicBreaks f ell hf)
  curve _ := f
  interval_pos := periodic_start_lt_end f ell hell hf
  lipschitz _ := hLip
  start_vertex j := mem_image.mpr ⟨_, subdivision_start_mem _ j, rfl⟩
  finish_vertex j := by
    unfold subdivisionEnd
    split_ifs with hnext
    · exact mem_image.mpr ⟨_, (periodicBreaks f ell hf).orderEmbOfFin_mem rfl _, rfl⟩
    · have he : f ell = f 0 := by simpa only [zero_add] using hper 0
      rw [he]
      exact mem_image.mpr ⟨0, zero_mem_periodicBreaks f ell hf, rfl⟩
  interval_injective := periodic_interval_injective f ell hell hf
  interior_avoids := periodic_interior_avoids_vertices f ell hell hf
  interiors_disjoint _ _ := periodic_interiors_disjoint f ell hell hf
  vertices_covered p hp := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    let j := ((periodicBreaks f ell hf).orderIsoOfFin rfl).symm ⟨t, ht⟩
    have hj : subdivisionStart (periodicBreaks f ell hf) j = t :=
      congrArg Subtype.val (((periodicBreaks f ell hf).orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
    exact ⟨j, congrArg f hj⟩

variable (f : ℝ → X) (ell : ℝ) (hell : 0 < ell)
    (hper : Function.Periodic f ell) (hLip : LipschitzWith 1 f)
    (hf : (badParameters f ell).Finite)

/-- The network is exactly the original full closed curve image. -/
theorem periodicNetwork_support :
    (periodicNetwork f ell hell hper hLip hf).support = range f := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, t, _, he⟩ := mem_iUnion.mp hp
    exact ⟨t, he⟩
  · rintro ⟨t, rfl⟩
    let s := toIcoMod hell 0 t
    have hs : s ∈ Ico 0 ell := toIcoMod_mem_Ico' hell t
    have he : f s = f t := hper.sub_zsmul_eq (toIcoDiv hell 0 t)
    obtain ⟨j, hj⟩ := subdivision_covers ell (periodicBreaks f ell hf)
      (zero_mem_periodicBreaks f ell hf) hs
    exact mem_iUnion.mpr ⟨j, s, ⟨hj.1, hj.2.le⟩, he⟩

/-- Subdivision does not duplicate any portion of the physical period. -/
theorem periodicNetwork_total_length :
    (∑ e : (periodicNetwork f ell hell hper hLip hf).Edge,
      ((periodicNetwork f ell hell hper hLip hf).finish e -
        (periodicNetwork f ell hell hper hLip hf).start e)) = ell :=
  subdivision_total_length ell (periodicBreaks f ell hf)
    (zero_mem_periodicBreaks f ell hf)
    (fun _ ht => (periodicBreaks_mem_period f ell hell hf ht).1)

/-- Every actual rotation counts each original period segment exactly twice.
This is a dart-walk length identity, not an RN metric-frontier assertion. -/
theorem periodicNetwork_boundary_walk_length
    (R : NetworkRotation (periodicNetwork f ell hell hper hLip hf)) :
    (∑ c, ∑ d ∈ R.cycleDarts (periodicNetwork f ell hell hper hLip hf) c,
      ((periodicNetwork f ell hell hper hLip hf).finish d.1 -
        (periodicNetwork f ell hell hper hLip hf).start d.1)) = 2 * ell :=
  (R.sum_boundary_weights _ _).trans
    (congrArg (fun t : ℝ => 2 * t) (periodicNetwork_total_length f ell hell hper hLip hf))

end WP.V5.Stage1.PrimitiveNetwork
