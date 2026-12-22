import Lake
open Lake DSL
package meta_engineer
@[default_target]
lean_lib MetaEngineer where
  roots := #[`CoreKernel, `Mutator, `EngineLoop, `DSL, `Emitter, `GameKernel, `WorldKernel, `Arena2D, `Protocol, `Reachability, `FixedBounds, `Safety, `Refinement, `Trace, `Lifecycle, `Witness, `CppSemantics, `Banking, `Int64Semantics, `ConstitutionEvolution, `ProofGateBench, `SkillLibrary, `UnifiedLedger, `EnsembleLoop, `Elevator, `Certificate, `RepairGate, `RepairCertificate, `Checkpoint, `CanonicalCertificate, `ProductGate, `TransactionGate, `BudgetGate, `BudgetedTransactionGate, `BudgetedRepairGate, `FourEyesGate, `QuorumGate, `DeadlineGate, `NonceGate, `SequenceGate, `VersionGate, `CapabilityGate, `RateLimitGate, `CircuitBreakerGate, `TwoPhaseGate, `RollbackGate, `LeaseGate, `QueueGate, `FencingGate, `DependencyGate, `WalGate, `CompactionGate, `ReplicationGate, `FailoverGate, `EpochGate, `SnapshotGate, `TruncationGate, `SessionGate, `WatchGate, `MultiWatchGate, `MerkleGate, `BatchMerkleGate, `SparseMerkleGate, `HistoryGate, `InclusionGate, `EquivocationGate, `CosignGate, `QuorumIntersection, `ByzantineThreshold, `AccountabilityGate, `GossipGate, `QuarantineGate, `UnifiedWitnessGate, `UnifiedGossipGate, `RecoveryGate, `UnifiedRecoveryGate, `GossipRecoveryGate, `RosterEpochGate, `RosterForkGate, `MultiForkGate, `ForkListGate, `ForkInstallGate, `GossipForkInstallGate, `MultiGossipForkInstallGate, `MeshGossipForkInstallGate, `EpidemicGossipGate, `EpidemicAllGate, `EpidemicStableGate, `EpidemicRoundsGate, `PartitionHealGate, `EpochRolloverGate, `MultiEpochGate, `EpochCatchUpGate, `RehabilitationGate, `PardonGate, `PardonEpidemicGate, `PardonBatchGate, `PardonOrderGate, `PardonInstallGate, `PardonSequentialInstallGate, `PardonReconcileGate, `PardonCascadeGate, `PardonClosureGate, `PardonConfluenceGate, `PardonMonotonicityGate, `PardonSubsetGate, `ThresholdPardonGate, `MajorityPardonGate, `FixedDenominatorPardonGate, `ExpiringPardonGate, `BenchAuditGate, `StrictProgressGate, `CostProgressGate, `AttemptCostGate, `DualMeasureGate, `DualAttemptGate, `BenchVerdictGate]
lean_exe meta_engineer where
  root := `Main

lean_exe meta_oracle where
  root := `Oracle
