# From subgroup pairs to the index weighted law

Jin Xu · [Subgroup Permutability in Generalized Dicyclic Groups and Parity Limits](https://doi.org/10.5281/zenodo.25646228) · [ORCID](https://orcid.org/0009-0006-3097-0405)

Additional proof snapshot for preprint v1. These files extend the Lean proofs available in the original archive.

The external choices, their index weights, the codimension variable and the conditional success probability are counted on a free cover of the quotient base.

Lean 4.37.1 with Std. Run `lake build Solution` and `lake comparator --json`.
Solution contains complete proofs for the statements listed below.
Challenge contains only statements with placeholders and their underlying definitions.
The comparator checks the named types and the actual proofs. A preflight is separate from registration.
Jin Xu planned the research, participated in formalization and checked the results. OpenAI Codex assisted in mathematical reasoning, writing, Lean proofs, testing and statement preparation.

## Targets for comparison

### Groups

[Dicyclic.Inversion.Base.minus](Solution.lean#L635), [Dicyclic.Inversion.inner_sub](Solution.lean#L655), [Dicyclic.Inversion.squareSpan_base](Solution.lean#L852), [Dicyclic.Inversion.Projection.map_zero](Solution.lean#L923), [Dicyclic.Inversion.Projection.map_neg](Solution.lean#L926), [Dicyclic.Inversion.Projection.pre_base](Solution.lean#L937), [Dicyclic.Inversion.Projection.image_base](Solution.lean#L953), [Dicyclic.Inversion.Projection.label_eq_iff](Solution.lean#L1014), [Dicyclic.Inversion.Base.int_mem](Solution.lean#L1095), [Dicyclic.Inversion.Base.coset_eq_iff](Solution.lean#L1169), [Dicyclic.Inversion.Base.join](Solution.lean#L1184), [Dicyclic.Inversion.Base.left_in](Solution.lean#L1193), [Dicyclic.Inversion.Base.right_in](Solution.lean#L1196), [Dicyclic.Inversion.Base.join_le_iff](Solution.lean#L1199), [Dicyclic.Inversion.Base.project_add](Solution.lean#L1211), [Dicyclic.Inversion.Base.project_onto](Solution.lean#L1215), [Dicyclic.Inversion.Projection.extLabel_injective](Solution.lean#L1246), [Dicyclic.Inversion.Projection.extLabel_permutes_iff](Solution.lean#L1254), [Dicyclic.Inversion.Lattice.up](Solution.lean#L1358), [Dicyclic.Inversion.Lattice.Presentation.related_range](Solution.lean#L1384), [Dicyclic.Inversion.Lattice.Presentation.down](Solution.lean#L1430), [Dicyclic.Inversion.Lattice.inner_cyclic_iff](Solution.lean#L1649)

### Flags

[Dicyclic.Flags.move_base](Solution.lean#L2001), [Dicyclic.Flags.move_dbl](Solution.lean#L2017), [Dicyclic.Flags.move_soc](Solution.lean#L2027)

### GroupTypes

[Dicyclic.Types.prune](Solution.lean#L2146), [Dicyclic.Types.masks_cover](Solution.lean#L2180), [Dicyclic.Types.positive](Solution.lean#L2206), [Dicyclic.Types.Hom.zero](Solution.lean#L2249), [Dicyclic.Types.Hom.neg](Solution.lean#L2254), [Dicyclic.Types.Hom.image_le](Solution.lean#L2268), [Dicyclic.Types.Iso.order_eq](Solution.lean#L2313), [Dicyclic.Types.order_strict](Solution.lean#L2352), [Dicyclic.Types.rep_tag](Solution.lean#L2389), [Dicyclic.Types.order_tag](Solution.lean#L2395), [Dicyclic.Types.index_tag](Solution.lean#L2400), [Dicyclic.Types.below_iff](Solution.lean#L2406), [Dicyclic.Types.index_divides](Solution.lean#L2409), [Dicyclic.Types.homogeneous](Solution.lean#L2419), [Dicyclic.Types.finite_add](Solution.lean#L2607), [Dicyclic.Types.half_val](Solution.lean#L2615), [Dicyclic.Types.scalar_half](Solution.lean#L2655), [Dicyclic.Types.shear_add](Solution.lean#L2674), [Dicyclic.Types.halve_zero](Solution.lean#L2688), [Dicyclic.Types.halve_add](Solution.lean#L2691), [Dicyclic.Types.halve_onto](Solution.lean#L2696), [Dicyclic.Types.shortest_root](Solution.lean#L2733), [Dicyclic.Types.TwoFactors.bit](Solution.lean#L2767), [Dicyclic.Types.TwoFactors.toggle_iso](Solution.lean#L2821)

### OrderTypes

[Dicyclic.OrderTypes.has_order](Solution.lean#L3535), [Dicyclic.OrderTypes.IsOrd.cyclic](Solution.lean#L3580)

### CyclicLimits

[Dicyclic.CyclicLimits.span_eq](Solution.lean#L5734), [Dicyclic.CyclicLimits.cons_surj](Solution.lean#L5905)

### Cover

[Dicyclic.Cover.free_four](Solution.lean#L6785), [Dicyclic.Cover.free_onto](Solution.lean#L6789), [Dicyclic.Cover.free_W](Solution.lean#L6794), [Dicyclic.Cover.free_card](Solution.lean#L6813), [Dicyclic.Cover.reduce_onto](Solution.lean#L6821), [Dicyclic.Cover.reduce_add](Solution.lean#L6830), [Dicyclic.Cover.Onto.zero](Solution.lean#L6844), [Dicyclic.Cover.Onto.neg](Solution.lean#L6849), [Dicyclic.Cover.Onto.sub](Solution.lean#L6854), [Dicyclic.Cover.Onto.pull_over](Solution.lean#L6890), [Dicyclic.Cover.Onto.push_pull](Solution.lean#L6896), [Dicyclic.Cover.Onto.pull_push](Solution.lean#L6907), [Dicyclic.Cover.Onto.pull_inj](Solution.lean#L6920), [Dicyclic.Cover.Onto.pull_sum](Solution.lean#L6924), [Dicyclic.Cover.Onto.pull_join](Solution.lean#L6936), [Dicyclic.Cover.Onto.cosets_inj](Solution.lean#L6948), [Dicyclic.Cover.Onto.cosets_onto](Solution.lean#L6957), [Dicyclic.Cover.Onto.index_eq](Solution.lean#L6964), [Dicyclic.Cover.Onto.kernel_size](Solution.lean#L6968), [Dicyclic.Cover.square_over](Solution.lean#L6980), [Dicyclic.Cover.kernel_coordinates](Solution.lean#L6994), [Dicyclic.Cover.kernel_in_W](Solution.lean#L7002), [Dicyclic.Cover.kernel](Solution.lean#L7013), [Dicyclic.Cover.kernel_dim](Solution.lean#L7021), [Dicyclic.Cover.lifted_over](Solution.lean#L7033), [Dicyclic.Cover.original_lift](Solution.lean#L7043), [Dicyclic.Cover.lift_original](Solution.lean#L7048), [Dicyclic.Cover.index_preserved](Solution.lean#L7054), [Dicyclic.Cover.outer_test](Solution.lean#L7062), [Dicyclic.Cover.label_test](Solution.lean#L7074), [Dicyclic.Cover.liftedBase_ext](Solution.lean#L7084), [Dicyclic.Cover.reindex](Solution.lean#L7094), [Dicyclic.Cover.external_cover](Solution.lean#L7121), [Dicyclic.Cover.external_weight](Solution.lean#L7134), [Dicyclic.Cover.doubles_image](Solution.lean#L7153), [Dicyclic.Cover.double_size](Solution.lean#L7163), [Dicyclic.Cover.double_quotient](Solution.lean#L7179), [Dicyclic.Cover.double_power](Solution.lean#L7196), [Dicyclic.Cover.defect_codim](Solution.lean#L7211), [Dicyclic.Cover.actual_codim](Solution.lean#L7216), [Dicyclic.Cover.quotient_soc](Solution.lean#L7222), [Dicyclic.Cover.good_double](Solution.lean#L7233), [Dicyclic.Cover.conditional](Solution.lean#L7248), [Dicyclic.Cover.sample_eq](Solution.lean#L7263), [Dicyclic.Cover.sample_total](Solution.lean#L7268), [Dicyclic.Cover.pair_sample](Solution.lean#L7273), [Dicyclic.Cover.pair_law](Solution.lean#L7281), [Dicyclic.Cover.moment_const](Solution.lean#L7288), [Dicyclic.Cover.reorder](Solution.lean#L7293), [Dicyclic.Cover.moment_quotient](Solution.lean#L7304), [Dicyclic.Cover.defect_bound](Solution.lean#L7315), [Dicyclic.Cover.expected_success](Solution.lean#L7322), [Dicyclic.Cover.outside_mean](Solution.lean#L7336)
